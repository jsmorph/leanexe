module

public import TestSupport.Hashing.HmacCases

@[expose] public section

/-! The cases of the modules `hmac_sha256` and `hmac_sha512` alone, for
`make file-hmac_sha256 cases-hmac_sha256` or `--cases hmac_sha512`. -/

def main : IO Unit := TestSupport.Hashing.HmacCases.cases
