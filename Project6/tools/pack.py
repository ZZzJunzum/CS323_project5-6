"""Package the source tree, with byte-identical ZIP metadata on Windows and Linux."""
import argparse, hashlib, io, zipfile
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
NAMES = ("IRGenerator IR Optimizer CallOptimizer ControlFlow BranchOptimizer LoopRotation "
         "Arithmetic RangeAnalysis Vectorizer LoopOptimizer WinnerReuse Recurrences CycleReduction").split()
FOLDER="src/main/java/impl/"
FILES=["Splc.g4"]+[FOLDER+name+".java" for name in NAMES]

def package():
    actual={p.relative_to(ROOT).as_posix() for p in (ROOT/FOLDER).rglob("*.java")}
    if actual != set(FILES[1:]): raise RuntimeError(f"Check the file list: {actual ^ set(FILES[1:])}")
    data=io.BytesIO()
    with zipfile.ZipFile(data,"w",compression=zipfile.ZIP_BZIP2,compresslevel=9) as archive:
        for name in FILES:
            info=zipfile.ZipInfo(name,(2026,12,16,3,6,20))
            info.create_system=0
            info.external_attr=0o600<<16
            archive.writestr(info,(ROOT/name).read_bytes(),compress_type=zipfile.ZIP_BZIP2,compresslevel=9)
    buf=data.getvalue()
    with zipfile.ZipFile(io.BytesIO(buf)) as z:
        if z.testzip() or any(z.read(f)!=(ROOT/f).read_bytes() for f in FILES):
            raise RuntimeError("ZIP verification failed")
    if len(buf)>128000: raise RuntimeError(f"ZIP is {len(buf)} bytes, over 128000")
    return buf

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,default=ROOT/"submission.zip",help="write or verify this ZIP")
    args=ap.parse_args()
    data=package()
    if args.out.exists():
        if args.out.read_bytes()!=data:
            raise SystemExit(f"{args.out} differs. Choose a new path with --out.")
    else:
        with args.out.open("xb") as f:
            f.write(data)
    print("OK",args.out,len(FILES),"entries",len(data),"bytes",hashlib.sha256(data).hexdigest())
