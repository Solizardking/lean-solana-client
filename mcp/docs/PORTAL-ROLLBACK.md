Portal (musebook-ai-gateway) before lean upstream: version 519b31b5-7590-4496-9f90-28763bfedcd9 (292-7=285 tools, 48 bindings).
Rollback: POST /accounts/$CF_ACCOUNT_ID/workers/scripts/musebook-ai-gateway/deployments {"strategy":"percentage","versions":[{"version_id":"519b31b5-7590-4496-9f90-28763bfedcd9","percentage":100}]}
The patched bundle is not committed (it is the full 17 MB worker); the only change is the one MCP_UPSTREAMS entry in PORTAL-PATCH.md.
