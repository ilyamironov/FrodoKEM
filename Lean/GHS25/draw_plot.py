"""Draw the page 6 vector chart. Run with Python 3 and ReportLab at the source root."""
from decimal import Decimal as D
from pathlib import Path
import os
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from Correctness.correctness import DATA, USERS
from Correctness.selector import PARAMS

def bounds(n):
    """Exponents of upper bounds on decryption failure in the fresh model."""
    assert USERS == 2**32
    one = D(DATA[n][1]) / 10
    union = one - 32
    worst = D(DATA[n][-1]) / 1000
    # (1 + 2u e_sel) delta_* with e_sel at most 2^-33 costs one bit.
    selected = D(PARAMS[n][-1]) / 1000 - 1
    return union, worst, selected, one

p = Path(os.environ.get("PLEX_FONT_DIR", "/usr/share/fonts/truetype/artifacts/ibm-plex-sans"))
if (p/'IBMPlexSans_700Bold.ttf').exists() and (p/'IBMPlexSans_400Regular.ttf').exists():
    fm.registerFont(TTFont('Plex', str(p/'IBMPlexSans_400Regular.ttf')))
    fm.registerFont(TTFont('PlexB',str(p/'IBMPlexSans_700Bold.ttf')))
    body, bold = 'Plex','PlexB'
else:
    body, bold = 'Helvetica','Helvetica-Bold'

W, H = 488, 178
c = Canvas('selection-plot.pdf',pagesize=(W,H),invariant=True)
c.setTitle('FrodoPKE decryption failure bounds at 2^32 users')
c.setAuthor('GHS25 on FrodoPKE')
ink, muted, rule, track = map(HexColor, ['#152F46','#455C70','#D9E3E9','#A7BBC4'])
colors = list(map(HexColor, ['#506175','#994605','#006B61','#38549A']))
keys = ('Union bound','Statistical worst user','Public-key selection (computational)','Single-user failure')

def label(x,y,t,col=ink,face=body,size=10,center=False):
    c.setFillColor(col)
    c.setFont(face,size)
    (c.drawCentredString if center else c.drawString)(x,y,t)

def line(x0,y0,x1,y1,color,w):
    c.setStrokeColor(color)
    c.setLineWidth(w)
    c.line(x0,y0,x1,y1)

def marker(x,y,i):
    c.setFillColor(colors[i])
    if i==0:
        c.rect(x-2.95,y-2.95,5.9,5.9,stroke=0,fill=1)
    elif i==1:
        c.circle(x,y,3.35,fill=1,stroke=0)
    else:
        points = [(0,4.1), (4,-2.9), (-4,-2.9)] if i==2 else [(0,4.1), (4.1,0), (0,-4.1), (-4.1,0)]
        path=c.beginPath()
        path.moveTo(x+points[0][0],y+points[0][1])
        for a,b in points[1:]:
            path.lineTo(x+a,y+b)
        path.close()
        c.drawPath(path,fill=1,stroke=0)

def X(t):
    return 87+(float(t)-100)*(384/160)

size=min(9.65,(W-79)/sum(fm.stringWidth(k,bold,1) for k in keys))
widths = [11+fm.stringWidth(k,bold,size) for k in keys]
gap = (W-5-sum(widths))/3
x=5.3
for i,(key,width) in enumerate(zip(keys,widths)):
    marker(x,169,i)
    label(x+7,165.6,key,colors[i],bold,size)
    x += width+gap

for v in range(100,261,20):
    line(X(v),18,X(v),156,rule,.56)
    label(X(v),4,str(v),muted,body,9.5,True)
for n,y in zip((640,976,1344),(134,87,40)):
    label(1,y-3.8,'Frodo-'+str(n),ink,bold,11)
    v=bounds(n)
    line(X(100),y,X(260),y,rule,.56)
    line(X(v[0]),y,X(v[-1]),y,track,1.55)
    for i,t in enumerate(v):
        x=X(t)
        high=i in (1,2)
        dy=4.6 if high else -4.6
        line(x,y,x,y+dy,colors[i],.96)
        marker(x,y+dy,i)
        label(x,y+(10.3 if high else -18.1),format(t,'.3f' if high else '.1f'),
              colors[i],bold,10.1,True)
c.showPage()
c.save()
