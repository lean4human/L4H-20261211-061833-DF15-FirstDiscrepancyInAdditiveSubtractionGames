import Mathlib

def wishpool_target_prop : Prop :=
  let choose (friendly : Bool) (best candidate : Nat × Nat) : Nat × Nat :=
    if best.1 < candidate.1 then candidate
    else if candidate.1 < best.1 then best
    else if friendly then (best.1, max best.2 candidate.2)
    else (best.1, min best.2 candidate.2)
  let outcome (moves : List Nat) (friendly : Bool) (heap : Nat) : Nat × Nat :=
    let history := Nat.rec
      (motive := fun _ => List (Nat × Nat))
      [(0, 0)]
      (fun smallerHeap previous =>
        let currentHeap := smallerHeap + 1
        let legal := moves.filter (fun move => decide (0 < move ∧ move ≤ currentHeap))
        let candidates := legal.map (fun move =>
          let continuation := (previous[move - 1]?).getD (0, 0)
          (move + continuation.2, continuation.1))
        candidates.foldl (choose friendly) (0, 0) :: previous)
      heap
    history.headD (0, 0)
  ∀ small middle large : Nat, 0 < small → small < middle → middle < large →
    large = small + middle →
    let moves := [small, middle, large]
    let discrepancy := fun heap : Nat => outcome moves true heap ≠ outcome moves false heap
    ((∃ heap : Nat, discrepancy heap) ↔ ¬ (small ∣ middle)) ∧
      ∀ n : Nat, n * small < middle → middle < (n + 1) * small →
        let firstHeap := (n + 2) * middle + n * large
        discrepancy firstHeap ∧ ∀ heap : Nat, heap < firstHeap → ¬ discrepancy heap
