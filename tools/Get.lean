import Cache.Requests
open Cache
def main (args : List String) : IO Unit := Cache.IO.CacheM.run do
  let h ← Cache.Hashing.getHashMemo ∅
  let sel ← h.filterByRootModules (args.map String.toName)
  IO.println s!"selected {sel.size} of {h.hashMap.size}"
  let n ← Cache.Requests.downloadFiles "leanprover-community/mathlib4" sel false true true true false true
  if n != 0 then throw <| IO.userError s!"{n} failed"
