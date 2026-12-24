import json

def save(path,doc):
    tmp=path.with_suffix(path.suffix+'.pending')
    tmp.write_text(json.dumps(doc,ensure_ascii=False,indent=2,allow_nan=False),encoding='utf8')
    tmp.replace(path)

