/-
Copyright 2026 Bob Stolzberg.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib
import FormalConjecturesUtil.Linters.ModuleDocstringLinter

/-!
# Full `183`-Vertex `ER(13)` Polarity Graph $C_4$-Freeness & Conic-Tangent-Secant Puncture
-/
set_option linter.style.moduleDocstring false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def pg2_13Pt (idx : Nat) : Nat × Nat × Nat :=
  if idx == 0 then (1, 0, 0)
  else if idx ≤ 13 then (idx - 1, 1, 0)
  else
    let t := idx - 14
    (t / 13, t % 13, 1)

def er13Adj (i j : Nat) : Bool :=
  (i != j) &&
  (let (x1, y1, z1) := pg2_13Pt i
   let (x2, y2, z2) := pg2_13Pt j
   (x1 * x2 + y1 * y2 + z1 * z2) % 13 == 0)

def deletedTangentSecant25 : List Nat :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
   35, 43, 64, 72, 80, 101, 109, 130, 138, 146, 167, 175]

def keepVertices158 : List Nat :=
  (List.range 183).filter (fun v => !(deletedTangentSecant25.contains v))

def sumNatList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

def puncturedDeg12DeficitHalfEdges : Nat :=
  sumNatList (keepVertices158.map (fun u =>
    let d := (keepVertices158.filter (fun v => er13Adj u v)).length
    if d < 12 then 12 - d else 0))

def er13RowMaskAux (u : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => (if er13Adj u v then 2 ^ v else 0) + er13RowMaskAux u vs

def isAtMostOneBit (m : Nat) : Bool :=
  Nat.land m (m - 1) == 0

def allPairsC4FreeList : List Nat → Bool
  | [] => true
  | m :: ms => (ms.all (fun m2 => isAtMostOneBit (Nat.land m m2))) && allPairsC4FreeList ms

def er13AllPairsC4Free : Bool :=
  let verts := List.range 183
  allPairsC4FreeList (verts.map (fun u => er13RowMaskAux u verts))

theorem erdos_552_er13_tangent_secant_four_edge_deficit :
    deletedTangentSecant25.length = 25 ∧
    keepVertices158.length = 158 ∧
    er13AllPairsC4Free = true ∧
    puncturedDeg12DeficitHalfEdges = 8 := by
  refine ⟨by decide, by decide, by decide, by decide⟩
