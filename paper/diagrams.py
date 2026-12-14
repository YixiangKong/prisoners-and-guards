"""Exact vector boards for the two manuscripts. Requires ReportLab."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
import os, sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "compute"))
from check import paths

root=Path(__file__).resolve().parent
os.chdir(root)
navy="#101010"
blue="#101010"
red="#555555"
teal="#000000"
pale="#FFFFFF"
grey="#999999"
dark="#222222"


def board(name,n,labels=False,region=None,redset=(),blueset=(),corners=()):
    c=canvas.Canvas(name+".pdf",pagesize=(n*36+2,n*36+2),invariant=1)
    c.setTitle(name)
    c.setAuthor("Yixiang Kong")
    for i in range(n*n):
        r,j=divmod(i,n)
        x,y=19+j*36,19+(n-r-1)*36
        hl=region is not None and i in region
        c.setFillColor(HexColor(pale if hl else "#FFFFFF" if (j+r)%2==0 else "#F6F6F6"))
        c.setStrokeColor(HexColor(grey))
        c.setLineWidth(.62)
        c.rect(x-18,y-18,36,36,stroke=1,fill=1)
        if i in corners:
            c.setStrokeColor(HexColor(teal))
            c.setLineWidth(1.6)
            c.rect(x-15,y-15,30,30,fill=0,stroke=1)
        if labels:
            if hl:
                c.setFillColor(HexColor(teal))
                c.circle(x,y,11.9,stroke=0,fill=1)
            c.setFillColor(HexColor("#FFFFFF" if hl else dark))
            c.setFont("Helvetica-Bold" if hl or region is None else "Helvetica",14 if region is not None else 16)
            c.drawCentredString(x,y-5,chr(65+i) if n==5 else format(i,"X"))
        if i in redset or i in blueset:
            if i in redset:
                c.setFillColor(HexColor(red))
                c.roundRect(x-11.6,y-11.6,23.2,23.2,2,fill=1,stroke=0)
                ch="R"
            else:
                c.setFillColor(HexColor(blue))
                c.circle(x,y,12.9,fill=1,stroke=0)
                ch="B"
            c.setFillColor(HexColor("#FFFFFF"))
            c.setFont("Helvetica-Bold",14)
            c.drawCentredString(x,y-4.8,ch)
    c.setLineWidth(1.25)
    c.setStrokeColor(HexColor("#333333"))
    c.rect(1,1,n*36,n*36,stroke=1,fill=0)
    c.save()


corners={0,4,20,24}
D=corners|{i for i in range(25) if i//5==2 or i%5==2}
board("region",5,True,D,corners=corners)
board("labels4",4,True)
for k,(p,r,b) in paths().items():
    board("end"+str(k),5,redset=r,blueset=b)
for j,(b,r) in enumerate([("3C",""),("36C","1"),("036C","19"),("037CE","19B")],1):
    board("four"+str(2*j),4,redset={int(x,16) for x in r},blueset={int(x,16) for x in b})
