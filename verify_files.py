from pathlib import Path
import hashlib
root=Path(__file__).resolve().parent
lines=(root/'SHA256SUMS').read_text('utf8').splitlines()
for line in lines:
    digest,filename=line.split('  ',1)
    f=(root/filename).resolve()
    if not f.is_relative_to(root) or hashlib.sha256(f.read_bytes()).hexdigest()!=digest:
        raise SystemExit('Mismatch: '+filename)
print('PASS',len(lines),'SHA-256 checks')
