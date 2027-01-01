"""Generate a candidate. The Lean proof checks it without trusting Python."""
from collections import Counter
from pathlib import Path
here = Path(__file__).resolve().parent
rows = (here / "spacefiller2-64.txt").read_text().splitlines()
assert len(rows) == 64 and all(len(row) == 64 for row in rows)
a = {(x-32,y-32) for y,row in enumerate(rows) for x,c in enumerate(row) if c=="O"}
assert len(a)==187

def step(cells):
    ns = Counter((x+i,y+j) for x,y in cells for i in (-1,0,1) for j in (-1,0,1) if i or j)
    return {p for p,n in ns.items() if n==3 or (n==2 and p in cells)}

def cut(x):
    if abs(x)<12: return x
    return (1 if x>=0 else -1)*(12+x%2)

# ASCII hex is unnecessary. Use one ASCII byte to encode six binary cells.
def write(name, bits):
    text = bytes(33 + sum(value<<i for i,value in enumerate(bits[j:j+6]))
                 for j in range(0,len(bits),6))
    (here / name).write_bytes(text)

prefix=bytearray(64*120*120)
border=bytearray(4*27*27*27)
for t in range(68):
    for x,y in a:
        assert max(abs(x),abs(y)) < 60
        if t<64:
            prefix[(t*120+x+60)*120+y+60]=1
        else:
            d=abs(x)+abs(y)-2*(t//4)
            if d>0:
                assert d<=26
                border[(((t%4)*27+cut(x)+13)*27+cut(y)+13)*27+d]=1
    a=step(a)
write("early.dat",prefix)
write("rim.dat",border)
