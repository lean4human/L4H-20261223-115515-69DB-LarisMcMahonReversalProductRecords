import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Target

def decodeReversalRow (i : ℕ) : List ℕ :=
  ((reversalTable[i]?).getD "").toList.map (fun digit => digit.toNat - 48)

private theorem decode_getD (i : ℕ) :
    ((decodeReversalRow (i / 200))[i % 200]?).getD 0 = reversalEntry i := by
  unfold decodeReversalRow reversalEntry
  simp only [List.getElem?_map]
  cases ((reversalTable[i / 200]?).getD "").toList[i % 200]? <;> simp

def actualReversalRow (i : ℕ) : List ℕ :=
  (List.range' (200 * i + 1) 200).map larisCount

def rowRecordsCheck (row : List ℕ) (start : ℕ) : Bool :=
  (row.zipIdx start).all fun (count, n) => decide (larisFirst.getD (count - 1) 0 ≤ n)

private def tableBatch (batch : ℕ) : Prop :=
  ∀ j : Fin 5,
    let row := 5 * batch + j.val
    actualReversalRow row = decodeReversalRow row ∧
      rowRecordsCheck (decodeReversalRow row) (200 * row + 1) = true

private def tailBatch (batch : ℕ) : Prop :=
  ∀ j : Fin 5,
    let row := 50 + 5 * batch + j.val
    rowRecordsCheck (actualReversalRow row) (200 * row + 1) = true

private theorem table0 : tableBatch 0 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table1 : tableBatch 1 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table2 : tableBatch 2 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table3 : tableBatch 3 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table4 : tableBatch 4 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table5 : tableBatch 5 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table6 : tableBatch 6 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table7 : tableBatch 7 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table8 : tableBatch 8 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table9 : tableBatch 9 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem tail0 : tailBatch 0 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem tail1 : tailBatch 1 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem tail2 : tailBatch 2 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem tail3 : tailBatch 3 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem tail4 : tailBatch 4 := by
  intro j
  fin_cases j <;> decide +kernel

private theorem table_batches (i : Fin 10) : tableBatch i.val := by
  fin_cases i
  · exact table0
  · exact table1
  · exact table2
  · exact table3
  · exact table4
  · exact table5
  · exact table6
  · exact table7
  · exact table8
  · exact table9

private theorem tail_batches (i : Fin 5) : tailBatch i.val := by
  fin_cases i
  · exact tail0
  · exact tail1
  · exact tail2
  · exact tail3
  · exact tail4

private theorem reversal_rows_chunk (i : Fin 50) :
    actualReversalRow i.val = decodeReversalRow i.val ∧
      rowRecordsCheck (decodeReversalRow i.val) (200 * i.val + 1) = true := by
  let batch : Fin 10 := ⟨i.val / 5, by have := i.isLt; omega⟩
  let offset : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
  have h := table_batches batch offset
  change actualReversalRow (5 * (i.val / 5) + i.val % 5) =
    decodeReversalRow (5 * (i.val / 5) + i.val % 5) ∧
      rowRecordsCheck (decodeReversalRow (5 * (i.val / 5) + i.val % 5))
        (200 * (5 * (i.val / 5) + i.val % 5) + 1) = true at h
  rwa [show 5 * (i.val / 5) + i.val % 5 = i.val by omega] at h

theorem reversal_table (i : Fin 10000) : larisCount (i.val + 1) = reversalEntry i.val := by
  let row : Fin 50 := ⟨i.val / 200, by have := i.isLt; omega⟩
  have hp : i.val % 200 < 200 := Nat.mod_lt _ (by decide)
  have hi := congrArg (fun xs : List ℕ => xs[i.val % 200]?.getD 0) (reversal_rows_chunk row).1
  change (actualReversalRow (i.val / 200))[i.val % 200]?.getD 0 =
    (decodeReversalRow (i.val / 200))[i.val % 200]?.getD 0 at hi
  rw [decode_getD] at hi
  simp only [actualReversalRow, List.getElem?_map, List.getElem?_range' hp, Nat.one_mul,
    Option.map_some, Option.getD_some] at hi
  rwa [show 200 * (i.val / 200) + 1 + i.val % 200 = i.val + 1 by omega] at hi

private theorem check_actual_row (i : Fin 75) :
    rowRecordsCheck (actualReversalRow i.val) (200 * i.val + 1) = true := by
  by_cases hi : i.val < 50
  · let sub : Fin 50 := ⟨i.val, hi⟩
    have hc := reversal_rows_chunk sub
    change actualReversalRow i.val = decodeReversalRow i.val ∧
      rowRecordsCheck (decodeReversalRow i.val) (200 * i.val + 1) = true at hc
    rw [hc.1]
    exact hc.2
  · let batch : Fin 5 := ⟨(i.val - 50) / 5, by have := i.isLt; omega⟩
    let offset : Fin 5 := ⟨(i.val - 50) % 5, Nat.mod_lt _ (by decide)⟩
    have h := tail_batches batch offset
    change rowRecordsCheck (actualReversalRow (50 + 5 * ((i.val - 50) / 5) + (i.val - 50) % 5))
      (200 * (50 + 5 * ((i.val - 50) / 5) + (i.val - 50) % 5) + 1) = true at h
    rwa [show 50 + 5 * ((i.val - 50) / 5) + (i.val - 50) % 5 = i.val by omega] at h

theorem reversal_record_lower_bound {n : ℕ} (hn : 0 < n) (hbound : n ≤ 15000) :
    larisFirst.getD (larisCount n - 1) 0 ≤ n := by
  let chunk : Fin 75 := ⟨(n - 1) / 200, by omega⟩
  have hoffset : (n - 1) % 200 < 200 := Nat.mod_lt _ (by decide)
  have hfound : ((actualReversalRow chunk.val).zipIdx (200 * chunk.val + 1))[(n - 1) % 200]? =
      some (larisCount n, n) := by
    change ((actualReversalRow ((n - 1) / 200)).zipIdx (200 * ((n - 1) / 200) + 1))[(n - 1) % 200]? = _
    simp only [List.getElem?_zipIdx, actualReversalRow, List.getElem?_map,
      List.getElem?_range' hoffset, Nat.one_mul, Option.map_some]
    rw [show 200 * ((n - 1) / 200) + 1 + (n - 1) % 200 = n by omega]
  have h := List.all_eq_true.mp (check_actual_row chunk) (larisCount n, n)
    (List.mem_iff_getElem?.mpr ⟨(n - 1) % 200, hfound⟩)
  exact decide_eq_true_eq.mp h

theorem reversal_first_indices (i : Fin 10) :
    let p := larisFirst.getD i.val 0
    0 < p ∧ larisCount p = i.val + 1 ∧
    (∀ j : ℕ, 0 < j → j < p → larisCount j ≠ i.val + 1) ∧
    (2 ≤ i.val → 0 ∈ Nat.digits 10 (larisProduct p)) := by
  have checked : ∀ j : Fin 10,
      let p := larisFirst.getD j.val 0
      0 < p ∧ p ≤ 14979 ∧ larisCount p = j.val + 1 ∧
        (2 ≤ j.val → 0 ∈ Nat.digits 10 (larisProduct p)) := by decide +kernel
  obtain ⟨hpos, hbound, hcount, hzero⟩ := checked i
  refine ⟨hpos, hcount, ?_, hzero⟩
  intro j hj hjp hc
  have hfirst := reversal_record_lower_bound hj (by omega)
  rw [hc, Nat.add_sub_cancel] at hfirst
  omega
