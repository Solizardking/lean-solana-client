import json,sys,urllib.request
url=sys.argv[1]; tok=sys.argv[2] if len(sys.argv)>2 and sys.argv[2]!='-' else None
def rpc(m,p=None,i=1):
    h={'content-type':'application/json','accept':'application/json, text/event-stream'}
    if tok:h['authorization']='Bearer '+tok
    r=urllib.request.urlopen(urllib.request.Request(url,json.dumps({'jsonrpc':'2.0','id':i,'method':m,'params':p or {}}).encode(),h),timeout=300)
    return json.loads(r.read())
print(rpc('initialize',{'protocolVersion':'2025-06-18','capabilities':{},'clientInfo':{'name':'t','version':'1'}})['result']['serverInfo'])
ts=rpc('tools/list')['result']['tools']; print([t['name'] for t in ts])
for name,args in json.loads(sys.argv[3]) if len(sys.argv)>3 else []:
    r=rpc('tools/call',{'name':name,'arguments':args})['result']
    print('###',name,'isError=',r['isError']); print(r['content'][0]['text'][:int(sys.argv[4]) if len(sys.argv)>4 else 1500])
