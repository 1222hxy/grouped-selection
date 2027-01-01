"""Recheck the existing Lean v4 evidence. No network access or rebuilding."""
import argparse
import hashlib
import re
import zipfile
from pathlib import Path

def require(condition, message):
    if not condition:
        raise ValueError(message)

def normalized(b):
    return b.replace(b'\r\n',b'\n').replace(b'\r',b'\n')

def verify(source=None):
    archive = Path(__file__).with_name("grouped-selection-lean-v4.zip")
    with zipfile.ZipFile(archive) as z:
        require(z.testzip() is None, 'bad ZIP CRC')
        filenames = sorted(n for n in z.namelist() if n.endswith('.lean'))
        log = normalized(z.read("lean-check.txt"))
        if source:
            require(log == normalized((source/"lean-check.txt").read_bytes()),"different log")
            require(filenames == sorted(p.name for p in source.glob("*.lean")), "file list")
        text = log.decode('utf8')
        pairs = re.findall(r'^(\w+) Source SHA256 ([a-f0-9]{64})$',text,re.M)
        require(len(filenames)==len(pairs)==14 and len(dict(pairs))==14,"source count")
        for file in filenames:
            data=normalized(z.read(file))
            if source:
                require(data == normalized((source/file).read_bytes()), file+' differs')
            name=file[:-5]
            digest=hashlib.sha256(data).hexdigest()
            require(digest==dict(pairs).get(name),file+' hash')
            require(name+' Exit: 0 ' in text,file+' exit')
            require(not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b',data),file+' forbidden token')
            print('PASS',file,digest)
    reports=re.findall(r"'GroupedSelection\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
    require(len(reports)==text.count("depends on axioms:")==124,'report count')
    for th, deps in reports:
        require(set(map(str.strip,deps.split(','))) <= {'propext','Classical.choice','Quot.sound'}, th)
    names=set(t for t,_ in reports)
    for name in ('minimax_limit','main_theorem','extreme_unique','second_lower',
                 'sample_limit','uniform_lower_mem','coeff_eight','stable_choice'):
        require(name in names, name)
    print('PASS 14 LF SHA-256 matches, 124 standard-axiom reports, 8 entry points, 0 forbidden tokens.')
    print('This compares sources and recorded results. Run verify.py in the Lean archive to recompile.')

if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--source',type=Path,help='optional local directory with the original Lean sources and log')
    verify(ap.parse_args().source)
