"""Check the rendered master. Requires Poppler pdftotext, PyMuPDF and pypdf."""
from pathlib import Path
import sys, re, subprocess
from decimal import localcontext
from unicodedata import normalize
from check_tables import LAYOUT, PAGE_ONE, PROFILES, USERS, check
import fitz
from pypdf import PdfReader

path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("GHS25.pdf")
reader=PdfReader(path)
assert not reader.is_encrypted
assert len(reader.pages)==len(reader.outline)==7
assert [reader.get_destination_page_number(b) for b in reader.outline]==list(range(7))
ids = 'summary five six seven eight findings sel'.split()
targets=reader.named_destinations
for n, name in enumerate(ids):
    assert reader.get_destination_page_number(targets[name])==n,(n,name)
for name,number in dict(selectioncost=6,event=6,explicit=4).items():
    assert reader.get_destination_page_number(targets[name])==number-1, name
links=0
external=set()
for page in reader.pages:
    for annot in page['/Annots']:
        act=annot.get_object()['/A']
        if act['/S']=='/GoTo':
            assert act['/D'] in targets, act
            links+=1
        elif act['/S']=='/URI':
            url=act['/URI']
            m=re.fullmatch(r'https://d1kjwivbowugqa\.cloudfront\.net/files/research/papers/(CIC-GlaHovSte26|CIC-GLNPSV25)\.pdf#page=(\d+)',url)
            assert m and 1<=int(m[2])<=(44 if m[1]=='CIC-GlaHovSte26' else 54), url
            external.add(url)
        else:
            raise AssertionError(act)
doc=fitz.open(path)
for page in doc:
    assert len(page.get_text().split())>225
    page_links=page.get_links()
    navigation=[e for e in page_links if e['from'].y0>790]
    assert [e.get('page') for e in navigation]==list(range(7)), navigation
    for e in page_links:
        if 'uri' in e: continue
        assert 0<=e.get('page',-1)<7,e
        words=page.get_textbox(e['from']+(-2,-4,2,4)).strip()
        page_number=re.search(r'\b[Pp]ages?\s+(\d+)\b',words)
        if page_number: assert int(page_number[1])==e['page']+1,(page.number,words,e)
    assert not re.search(r'\b[Pp]ages?\s+(?:[89]|[1-9]\d+)\b',page.get_text())
    assert not any(x in page.get_text() for x in ('??','undefined reference','/ 14','/ 26'))
    for b in page.get_text("words"):
        assert 43<=b[0] and b[2] <= 553, (page.number,b)
        assert 21<=b[1] and b[3] <= 822, (page.number,b)
print(f'7 pages, 7 matching bookmarks, {links} internal links resolved, text within margins, no encryption.')
txt=subprocess.check_output(['pdftotext','-layout',str(path),'-'],text=True).split('\f')
assert len(txt)==8
def cells(s):
    return re.findall(r'\d+\.\d\d|—',s)
def field(s,a,b):
    return s.split(a,1)[1].split(b,1)[0]
def compare(a,b):
    assert len(a)==len(b), (len(a),len(b),a)
    for i,(x,y) in enumerate(zip(a,b)):
        assert x==y,(i,x,y)
    return len(a)
with localcontext() as ctx:
    ctx.prec=180
    ctx.Emin=-40000000
    check()
    first=[v.replace('-','—') for key, *_ in LAYOUT for v in PAGE_ONE[key].split()]
    count=compare(cells(field(txt[0],'Model','Public selection.')),first)
assert count==99
# Poppler checks values in visual order. PyMuPDF's content order keeps the
# two radical signs with their PKE terms, even when they extend above a row.
def compact(text):
    return "".join(normalize("NFKC", text).split())

table = compact(field(doc[0].get_text(), "Model", "Public selection."))
head = "BoundPKEFrodo-640Frodo-976Frodo-1344term" + compact("(1,1)(1,2⁶⁴)(2³²,2⁶⁴)") * 3
assert table.startswith(head), "Changed profile or case headings"
table = table[len(head):]
for key, model, title, term in LAYOUT:
    expected = compact(model + title.replace("$", "") + term.replace(r"\sqrt{rP}", "√rP")
                       + PAGE_ONE[key].replace("-", "—"))
    assert table.startswith(expected), f"PDF mismatch at {key}: {table[:len(expected)]}"
    table = table[len(expected):]
assert not table, f"Unexpected PDF row: {table}"
assert "Classical explicit rejection" in txt[3]
print('The rendered headings, labels, PKE terms and 99 entries match the page-one comparison.')

# Verify the series labels, values, profile assignments and positions of all 12 points.
from Correctness.correctness import DATA
from Correctness.selector import PARAMS
from decimal import Decimal as D

chart = doc[5]
for key in ('Union bound', 'Statistical worst user', 'Public-key selection (computational)', 'Single-user failure'):
    assert chart.search_for(key), key
words = [(word[4], (word[0]+word[2])/2, (word[1]+word[3])/2) for word in chart.get_text('words')]
tick = {int(t): x for t,x,y in words if t.isdigit() and int(t) in range(100,261,20)}
assert len(tick)==9
marks=[p["rect"] for p in chart.get_drawings() if p.get("fill") and 5 < p["rect"].width < 9]
assert USERS == 2**32
for n,(k,single) in PROFILES.items():
    y0,=[y for t,x,y in words if t == 'Frodo-'+str(n) and x < tick[100] and y < chart.search_for('260')[0].y1]
    v0 = D(single)
    v1 = D(DATA[n][-1])/1000
    v2 = D(PARAMS[n][-1])/1000 - 1  # log2(1 + 2 * 2^32 * 2^-33) = 1
    expected = [f'{v0-32:.1f}',f'{v1:.3f}',f'{v2:.3f}',f'{v0:.1f}']
    for j,text in enumerate(expected):
        x0 = tick[100]+(float(text)-100)*(tick[260]-tick[100])/160
        x,y = next((x,y) for t,x,y in words if text==t and abs(y-y0)<19)
        assert abs(x-x0)<0.2, (n,j,text,x,x0)
        sign = 1 if j in (0,3) else -1
        assert (y-y0)*sign>10
        assert any(abs((r.x0+r.x1)/2-x0)<0.2 and 3<((r.y0+r.y1)/2-y0)*sign<6.5 for r in marks), (n,j,text)
print('All 12 chart markers and their labels on page 6 match the four failure bounds.')
