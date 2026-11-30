module

public import TestSupport.OrderBook.Cases

@[expose] public section

/-! The cases of the module `orderbook` alone, for `make file-orderbook cases-orderbook`. -/

def main : IO Unit := TestSupport.OrderBook.Cases.cases
