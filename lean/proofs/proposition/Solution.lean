import Target

private def df15Choose (friendly : Bool) (best candidate : Nat × Nat) : Nat × Nat :=
  if best.1 < candidate.1 then candidate
  else if candidate.1 < best.1 then best
  else if friendly then (best.1, max best.2 candidate.2)
  else (best.1, min best.2 candidate.2)

private def df15History (moves : List Nat) (friendly : Bool) : Nat → List (Nat × Nat) :=
  Nat.rec
    (motive := fun _ => List (Nat × Nat))
    [(0, 0)]
    (fun smallerHeap previous =>
      let currentHeap := smallerHeap + 1
      let legal := moves.filter (fun move => decide (0 < move ∧ move ≤ currentHeap))
      let candidates := legal.map (fun move =>
        let continuation := (previous[move - 1]?).getD (0, 0)
        (move + continuation.2, continuation.1))
      candidates.foldl (df15Choose friendly) (0, 0) :: previous)

private def df15Outcome (moves : List Nat) (friendly : Bool) (heap : Nat) : Nat × Nat :=
  (df15History moves friendly heap).headD (0, 0)

private lemma df15History_cons (moves : List Nat) (friendly : Bool) (h : Nat) :
    df15History moves friendly (h + 1) =
      ((moves.filter (fun move => decide (0 < move ∧ move ≤ h + 1))).map (fun move =>
        let continuation := ((df15History moves friendly h)[move - 1]?).getD (0, 0)
        (move + continuation.2, continuation.1))).foldl (df15Choose friendly) (0, 0) ::
      df15History moves friendly h := rfl

private lemma df15History_getElem?_eq (moves : List Nat) (friendly : Bool) :
    ∀ h j : Nat, j ≤ h →
      (df15History moves friendly h)[j]? = some (df15Outcome moves friendly (h - j)) := by
  intro h
  induction h with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | succ h ih =>
    intro j hj
    cases j with
    | zero =>
      simp [df15Outcome, df15History_cons]
    | succ j =>
      have hle : j ≤ h := by omega
      have hsub : h + 1 - (j + 1) = h - j := by omega
      rw [hsub, df15History_cons]
      simpa using ih j hle

private lemma df15Outcome_zero (moves : List Nat) (friendly : Bool) :
    df15Outcome moves friendly 0 = (0, 0) := rfl

private lemma df15Outcome_succ (moves : List Nat) (friendly : Bool) (h : Nat) :
    df15Outcome moves friendly (h + 1) =
      ((moves.filter (fun move => decide (0 < move ∧ move ≤ h + 1))).map (fun move =>
        let continuation := df15Outcome moves friendly (h + 1 - move)
        (move + continuation.2, continuation.1))).foldl (df15Choose friendly) (0, 0) := by
  unfold df15Outcome
  rw [df15History_cons]
  simp only [List.headD_cons]
  congr 1
  apply List.map_congr_left
  intro mv hmv
  have hmem := (List.mem_filter.mp hmv).2
  simp only [decide_eq_true_eq] at hmem
  have hle : mv - 1 ≤ h := by omega
  have hget := df15History_getElem?_eq moves friendly h (mv - 1) hle
  have hsub : h - (mv - 1) = h + 1 - mv := by omega
  rw [hget, hsub]
  rfl

private lemma df15Choose_preserves_sum (friendly : Bool) (S : Nat) (a b : Nat × Nat)
    (ha : a = (0, 0) ∨ a.1 + a.2 = S) (hb : b.1 + b.2 = S) (hbpos : 0 < b.1) :
    (df15Choose friendly a b).1 + (df15Choose friendly a b).2 = S := by
  unfold df15Choose
  rcases ha with rfl | ha
  · simp [hbpos, hb]
  · cases friendly <;> split_ifs <;> omega

private lemma df15Foldl_sum (friendly : Bool) (S : Nat) (L : List (Nat × Nat))
    (hLne : L ≠ []) (hL : ∀ p ∈ L, p.1 + p.2 = S ∧ 0 < p.1) :
    (L.foldl (df15Choose friendly) (0, 0)).1 + (L.foldl (df15Choose friendly) (0, 0)).2 = S := by
  have hgen : ∀ (M : List (Nat × Nat)) (acc : Nat × Nat),
      (acc.1 + acc.2 = S) → (∀ p ∈ M, p.1 + p.2 = S ∧ 0 < p.1) →
      (M.foldl (df15Choose friendly) acc).1 + (M.foldl (df15Choose friendly) acc).2 = S := by
    intro M
    induction M with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hM
      apply ih
      · exact df15Choose_preserves_sum friendly S acc x (Or.inr hacc) (hM x List.mem_cons_self).1 (hM x List.mem_cons_self).2
      · intro p hp; exact hM p (List.mem_cons_of_mem x hp)
  cases L with
  | nil => contradiction
  | cons x xs =>
    simp only [List.foldl_cons]
    have hx := hL x List.mem_cons_self
    have hstep : (df15Choose friendly (0, 0) x).1 + (df15Choose friendly (0, 0) x).2 = S :=
      df15Choose_preserves_sum friendly S (0, 0) x (Or.inl rfl) hx.1 hx.2
    exact hgen xs _ hstep (fun p hp => hL p (List.mem_cons_of_mem x hp))

private lemma df15Choose_eq_of_same_sum (S : Nat) (a b : Nat × Nat)
    (ha : a = (0, 0) ∨ a.1 + a.2 = S) (hb : b.1 + b.2 = S) (hbpos : 0 < b.1) :
    df15Choose true a b = df15Choose false a b := by
  unfold df15Choose
  rcases ha with rfl | ha
  · simp [hbpos]
  · by_cases h1 : a.1 < b.1
    · simp [h1]
    · by_cases h2 : b.1 < a.1
      · simp [h1, h2]
      · have h2eq : a.2 = b.2 := by omega
        simp [h1, h2, h2eq]

private lemma df15Foldl_true_eq_false_of_same_sum (S : Nat) (L : List (Nat × Nat))
    (hL : ∀ p ∈ L, p.1 + p.2 = S ∧ 0 < p.1) :
    L.foldl (df15Choose true) (0, 0) = L.foldl (df15Choose false) (0, 0) := by
  have hgen : ∀ (M : List (Nat × Nat)) (acc : Nat × Nat),
      (acc = (0, 0) ∨ acc.1 + acc.2 = S) →
      (∀ p ∈ M, p.1 + p.2 = S ∧ 0 < p.1) →
      M.foldl (df15Choose true) acc = M.foldl (df15Choose false) acc := by
    intro M
    induction M with
    | nil => intro acc _ _; rfl
    | cons x xs ih =>
      intro acc hacc hM
      simp only [List.foldl_cons]
      have hx := hM x List.mem_cons_self
      rw [df15Choose_eq_of_same_sum S acc x hacc hx.1 hx.2]
      apply ih
      · exact Or.inr (df15Choose_preserves_sum false S acc x hacc hx.1 hx.2)
      · intro p hp; exact hM p (List.mem_cons_of_mem x hp)
  exact hgen L (0, 0) (Or.inl rfl) hL

private lemma df15Outcome_div_sum (s m l : Nat) (hs : 0 < s) (hsm : s < m) (hl : l = s + m)
    (hdiv : s ∣ m) (friendly : Bool) :
    ∀ h : Nat, (df15Outcome [s, m, l] friendly h).1 + (df15Outcome [s, m, l] friendly h).2 =
      h - h % s := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero =>
      simp [df15Outcome_zero]
    | succ h =>
      rw [df15Outcome_succ]
      by_cases hlt : h + 1 < s
      · have hfilt : ([s, m, l].filter (fun mv => decide (0 < mv ∧ mv ≤ h + 1))) = [] := by
          simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
          have h1 : ¬ (0 < s ∧ s ≤ h + 1) := by omega
          have h2 : ¬ (0 < m ∧ m ≤ h + 1) := by omega
          have h3 : ¬ (0 < l ∧ l ≤ h + 1) := by omega
          simp [h1, h2, h3]
        rw [hfilt]
        simp only [List.map_nil, List.foldl_nil]
        have hmod : (h + 1) % s = h + 1 := Nat.mod_eq_of_lt hlt
        omega
      · have hge : s ≤ h + 1 := by omega
        have hne : (([s, m, l].filter (fun mv => decide (0 < mv ∧ mv ≤ h + 1))).map (fun mv =>
            let cont := df15Outcome [s, m, l] friendly (h + 1 - mv)
            (mv + cont.2, cont.1))) ≠ [] := by
          intro hemp
          have hmem : s ∈ [s, m, l].filter (fun mv => decide (0 < mv ∧ mv ≤ h + 1)) := by
            simp [hs, hge]
          have hmem2 := List.mem_map_of_mem (f := fun mv =>
            let cont := df15Outcome [s, m, l] friendly (h + 1 - mv)
            (mv + cont.2, cont.1)) hmem
          rw [hemp] at hmem2
          exact List.not_mem_nil hmem2
        apply df15Foldl_sum friendly (h + 1 - (h + 1) % s) _ hne
        intro p hp
        rcases List.mem_map.mp hp with ⟨mv, hmv, rfl⟩
        rcases List.mem_filter.mp hmv with ⟨hmv_in, hmv_ok⟩
        simp only [decide_eq_true_eq] at hmv_ok
        have hlt_h : h + 1 - mv < h + 1 := by omega
        have ih_mv := ih (h + 1 - mv) hlt_h
        have hmv_div : s ∣ mv := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmv_in
          rcases hmv_in with h1 | h2 | h3
          · rw [h1]
          · rw [h2]; exact hdiv
          · rw [h3, hl]; exact dvd_add (dvd_refl s) hdiv
        obtain ⟨q, hq⟩ := hmv_div
        have hmod_eq : (h + 1 - mv) % s = (h + 1) % s := by
          have hadd : h + 1 - mv + s * q = h + 1 := by omega
          calc (h + 1 - mv) % s
              = (h + 1 - mv + s * q) % s := (Nat.add_mul_mod_self_left _ _ _).symm
            _ = (h + 1) % s := by rw [hadd]
        have hmod_le : (h + 1 - mv) % s ≤ h + 1 - mv := Nat.mod_le _ _
        dsimp only
        omega

private lemma df15Outcome_div_eq (s m l : Nat) (hs : 0 < s) (hsm : s < m) (hl : l = s + m)
    (hdiv : s ∣ m) :
    ∀ h : Nat, df15Outcome [s, m, l] true h = df15Outcome [s, m, l] false h := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero => rfl
    | succ h =>
      rw [df15Outcome_succ, df15Outcome_succ]
      have hmap :
          ([s, m, l].filter (fun mv => decide (0 < mv ∧ mv ≤ h + 1))).map (fun mv =>
            let cont := df15Outcome [s, m, l] true (h + 1 - mv)
            (mv + cont.2, cont.1)) =
          ([s, m, l].filter (fun mv => decide (0 < mv ∧ mv ≤ h + 1))).map (fun mv =>
            let cont := df15Outcome [s, m, l] false (h + 1 - mv)
            (mv + cont.2, cont.1)) := by
        apply List.map_congr_left
        intro mv hmv
        have hok := (List.mem_filter.mp hmv).2
        simp only [decide_eq_true_eq] at hok
        have heq := ih (h + 1 - mv) (by omega)
        simp [heq]
      rw [hmap]
      apply df15Foldl_true_eq_false_of_same_sum (h + 1 - (h + 1) % s)
      intro p hp
      rcases List.mem_map.mp hp with ⟨mv, hmv, rfl⟩
      rcases List.mem_filter.mp hmv with ⟨hmv_in, hmv_ok⟩
      simp only [decide_eq_true_eq] at hmv_ok
      have hsum := df15Outcome_div_sum s m l hs hsm hl hdiv false (h + 1 - mv)
      have hmv_div : s ∣ mv := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmv_in
        rcases hmv_in with h1 | h2 | h3
        · rw [h1]
        · rw [h2]; exact hdiv
        · rw [h3, hl]; exact dvd_add (dvd_refl s) hdiv
      obtain ⟨q, hq⟩ := hmv_div
      have hmod_eq : (h + 1 - mv) % s = (h + 1) % s := by
        have hadd : h + 1 - mv + s * q = h + 1 := by omega
        calc (h + 1 - mv) % s
            = (h + 1 - mv + s * q) % s := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = (h + 1) % s := by rw [hadd]
      have hmod_le : (h + 1 - mv) % s ≤ h + 1 - mv := Nat.mod_le _ _
      dsimp only
      omega

private lemma df15Foldl_eq_best (friendly : Bool) (best : Nat × Nat) (L : List (Nat × Nat))
    (hpos : 0 < best.1)
    (hmem : best ∈ L)
    (hle : ∀ p ∈ L, p.1 ≤ best.1 ∧ (p.1 = best.1 → p.2 = best.2)) :
    L.foldl (df15Choose friendly) (0, 0) = best := by
  have hgen : ∀ (M : List (Nat × Nat)) (acc : Nat × Nat),
      (acc.1 ≤ best.1 ∧ (acc.1 = best.1 → acc.2 = best.2)) →
      (∀ p ∈ M, p.1 ≤ best.1 ∧ (p.1 = best.1 → p.2 = best.2)) →
      (acc = best ∨ best ∈ M) →
      M.foldl (df15Choose friendly) acc = best := by
    intro M
    induction M with
    | nil =>
      intro acc _ _ hor
      rcases hor with rfl | hno
      · rfl
      · cases hno
    | cons x xs ih =>
      intro acc hacc hM hor
      simp only [List.foldl_cons]
      have hx := hM x List.mem_cons_self
      have hacc' : (df15Choose friendly acc x).1 ≤ best.1 ∧
          ((df15Choose friendly acc x).1 = best.1 → (df15Choose friendly acc x).2 = best.2) := by
        by_cases h1 : acc.1 < x.1
        · simp only [df15Choose, h1, ↓reduceIte]; exact hx
        · by_cases h2 : x.1 < acc.1
          · simp only [df15Choose, h1, h2, ↓reduceIte]; exact hacc
          · cases friendly
            · simp only [df15Choose, h1, h2, ↓reduceIte, Bool.false_eq_true]
              exact ⟨hacc.1, fun heq => by rw [hacc.2 heq, hx.2 (by omega)]; simp⟩
            · simp only [df15Choose, h1, h2, ↓reduceIte]
              exact ⟨hacc.1, fun heq => by rw [hacc.2 heq, hx.2 (by omega)]; simp⟩
      apply ih _ hacc' (fun p hp => hM p (List.mem_cons_of_mem x hp))
      rcases hor with hacc_eq | hmem'
      · left
        subst hacc_eq
        by_cases h1 : acc.1 < x.1
        · omega
        · by_cases h2 : x.1 < acc.1
          · simp [df15Choose, h1, h2]
          · have hxeq : x.2 = acc.2 := hx.2 (by omega)
            cases friendly <;> simp [df15Choose, h1, h2, hxeq]
      · rcases List.mem_cons.mp hmem' with rfl | htail
        · left
          by_cases h1 : acc.1 < best.1
          · simp [df15Choose, h1]
          · by_cases h2 : best.1 < acc.1
            · omega
            · have haeq : acc.2 = best.2 := hacc.2 (by omega)
              have h1eq : acc.1 = best.1 := by omega
              cases friendly
              · simp only [df15Choose, h1, h2, ↓reduceIte, Bool.false_eq_true]
                exact Prod.ext h1eq (by simp [haeq])
              · simp only [df15Choose, h1, h2, ↓reduceIte]
                exact Prod.ext h1eq (by simp [haeq])
        · exact Or.inr htail
  exact hgen L (0, 0) ⟨Nat.zero_le _, fun h => by omega⟩ hle (Or.inr hmem)

private def df15G0 (s m r : Nat) : Nat × Nat :=
  if r < m then (s * ((r / s + 1) / 2), s * (r / s / 2)) else (m, 0)

private def df15Ak (s m k r : Nat) : Nat :=
  if r < m - k * s then 0 else (m - k * s) + ((r - (m - k * s)) / s) * s

private def df15Gk (s m k r : Nat) : Nat × Nat :=
  let base := df15G0 s m r
  let ak := df15Ak s m k r
  if base.1 < ak then (ak, 0) else base

private def df15F (s m h : Nat) : Nat × Nat :=
  let l := s + m
  let b := h / l
  let r := h % l
  let k := b / 2
  let g := df15Gk s m k r
  if b % 2 = 0 then (k * l + g.1, k * l + g.2)
  else ((k + 1) * l + g.2, k * l + g.1)

private lemma df15G0_sum_le (s m r : Nat) (hr : r < m) :
    (df15G0 s m r).1 + (df15G0 s m r).2 = s * (r / s) := by
  simp only [df15G0, hr, ↓reduceIte]
  have h1 : (r / s + 1) / 2 + r / s / 2 = r / s := by omega
  calc s * ((r / s + 1) / 2) + s * (r / s / 2)
      = s * ((r / s + 1) / 2 + r / s / 2) := (Nat.mul_add _ _ _).symm
    _ = s * (r / s) := by rw [h1]

private lemma df15G0_fst_lt_m (s m r : Nat) (hr : r < m) :
    (df15G0 s m r).1 < m := by
  have hsum := df15G0_sum_le s m r hr
  have hle : s * (r / s) ≤ r := Nat.mul_div_le r s
  omega

private lemma df15G0_snd_le_fst (s m r : Nat) :
    (df15G0 s m r).2 ≤ (df15G0 s m r).1 := by
  unfold df15G0
  split_ifs
  · exact Nat.mul_le_mul_left s (by omega)
  · exact Nat.zero_le _

private lemma df15G0_sub_s (s m r : Nat) (hs : 0 < s) (hrs : s ≤ r) (hrm : r < m) :
    (s + (df15G0 s m (r - s)).2, (df15G0 s m (r - s)).1) = df15G0 s m r := by
  have hrm' : r - s < m := by omega
  simp only [df15G0, hrm, hrm', ↓reduceIte]
  have hdiv : (r - s) / s + 1 = r / s := by
    have h1 : r - s + s = r := by omega
    have h2 : (r - s + s) / s = (r - s) / s + 1 := Nat.add_div_right _ hs
    rw [h1] at h2
    exact h2.symm
  rw [← hdiv]
  apply Prod.ext
  · have hq : 1 + (r - s) / s / 2 = ((r - s) / s + 1 + 1) / 2 := by omega
    calc s + s * ((r - s) / s / 2)
        = s * (1 + (r - s) / s / 2) := by ring
      _ = s * (((r - s) / s + 1 + 1) / 2) := by rw [hq]
  · rfl

private lemma df15G0_add_s_lt (s m r : Nat) (hs : 0 < s) (hrm : r + s < m) :
    df15G0 s m (r + s) = (s + (df15G0 s m r).2, (df15G0 s m r).1) := by
  have h := df15G0_sub_s s m (r + s) hs (by omega) hrm
  simpa [Nat.add_sub_cancel] using h.symm

private lemma df15Ak_le_r (s m k r : Nat) : df15Ak s m k r ≤ r := by
  unfold df15Ak
  split_ifs with h
  · exact Nat.zero_le _
  · have h1 : (r - (m - k * s)) / s * s ≤ r - (m - k * s) := Nat.div_mul_le_self _ _
    omega

private lemma df15Ak_ge_m (s m k r : Nat) (hs : 0 < s) (hkm : k * s ≤ m)
    (hrm : m ≤ r) (hrl : r < s + m) :
    df15Ak s m k r = m := by
  unfold df15Ak
  have hnot : ¬ (r < m - k * s) := by omega
  simp only [hnot, ↓reduceIte]
  have hge : k * s ≤ r - (m - k * s) := by omega
  have hlt : r - (m - k * s) < (k + 1) * s := by
    have : (k + 1) * s = k * s + s := by ring
    omega
  have hdiv : (r - (m - k * s)) / s = k := by
    have h1 : k ≤ (r - (m - k * s)) / s := (Nat.le_div_iff_mul_le hs).mpr hge
    have h2 : (r - (m - k * s)) / s < k + 1 := (Nat.div_lt_iff_lt_mul hs).mpr hlt
    omega
  rw [hdiv]
  omega

private lemma df15Ak_mod_s (s m k r : Nat) (hkm : k * s ≤ m) (hr : m - k * s ≤ r) :
    df15Ak s m k r % s = m % s := by
  unfold df15Ak
  have hnot : ¬ (r < m - k * s) := by omega
  simp only [hnot, ↓reduceIte]
  rw [Nat.add_mul_mod_self_right]
  have hadd : m - k * s + k * s = m := by omega
  calc (m - k * s) % s
      = (m - k * s + k * s) % s := (Nat.add_mul_mod_self_right _ _ _).symm
    _ = m % s := by rw [hadd]

private lemma df15Ak_ne_G0_fst (s m k r : Nat) (hkm : k * s ≤ m) (hndiv : m % s ≠ 0)
    (hrm : r < m) (hpos : 0 < df15Ak s m k r) :
    df15Ak s m k r ≠ (df15G0 s m r).1 := by
  intro heq
  have hge : m - k * s ≤ r := by
    by_contra hlt
    push Not at hlt
    simp [df15Ak, hlt] at hpos
  have h1 : df15Ak s m k r % s = m % s := df15Ak_mod_s s m k r hkm hge
  have h2 : (df15G0 s m r).1 % s = 0 := by
    simp only [df15G0, hrm, ↓reduceIte]
    exact Nat.mul_mod_right s _
  rw [heq] at h1
  omega

private lemma df15Ak_mono_k (s m k r : Nat) (hs : 0 < s) (hk : 1 ≤ k) (hkm : k * s ≤ m) :
    df15Ak s m (k - 1) r ≤ df15Ak s m k r := by
  unfold df15Ak
  have hks : (k - 1) * s + s = k * s := by
    have : k = k - 1 + 1 := by omega
    conv_rhs => rw [this]
    ring
  split_ifs with h1 h2 h2
  · exact le_refl 0
  · exact Nat.zero_le _
  · omega
  · have heq : r - (m - k * s) = (r - (m - (k - 1) * s)) + s := by omega
    rw [heq, Nat.add_div_right _ hs]
    have hmul : ((r - (m - (k - 1) * s)) / s + 1) * s = (r - (m - (k - 1) * s)) / s * s + s := by ring
    omega

private lemma df15Ak_pred_add_s (s m k r : Nat) (hs : 0 < s) (hk : 1 ≤ k) (hkm : k * s ≤ m) :
    df15Ak s m (k - 1) (r + s) = if r < m - k * s then 0 else df15Ak s m k r + s := by
  have hks : (k - 1) * s + s = k * s := by
    have : k = k - 1 + 1 := by omega
    conv_rhs => rw [this]
    ring
  unfold df15Ak
  by_cases h : r < m - k * s
  · have h1 : r + s < m - (k - 1) * s := by omega
    simp [h, h1]
  · have h1 : ¬ (r + s < m - (k - 1) * s) := by omega
    have hsub : r + s - (m - (k - 1) * s) = r - (m - k * s) := by omega
    simp only [h, h1, ↓reduceIte, hsub]
    omega

private lemma df15Ak_add_s (s m k r : Nat) (hs : 0 < s) (hr : m - k * s ≤ r) :
    df15Ak s m k (r + s) = df15Ak s m k r + s := by
  unfold df15Ak
  have h1 : ¬ (r < m - k * s) := by omega
  have h2 : ¬ (r + s < m - k * s) := by omega
  have hsub : r + s - (m - k * s) = (r - (m - k * s)) + s := by omega
  simp only [h1, h2, ↓reduceIte, hsub, Nat.add_div_right _ hs]
  have hmul : ((r - (m - k * s)) / s + 1) * s = (r - (m - k * s)) / s * s + s := by ring
  omega

private lemma df15Gk_ge_m (s m k r : Nat) (hs : 0 < s) (hkm : k * s ≤ m)
    (hrm : m ≤ r) (hrl : r < s + m) :
    df15Gk s m k r = (m, 0) := by
  unfold df15Gk
  have hg0 : df15G0 s m r = (m, 0) := by simp [df15G0, Nat.not_lt.mpr hrm]
  have hak : df15Ak s m k r = m := df15Ak_ge_m s m k r hs hkm hrm hrl
  simp [hg0, hak]

private lemma df15Gk_lt_m_fst_lt (s m k r : Nat) (hrm : r < m) :
    (df15Gk s m k r).1 < m := by
  unfold df15Gk
  dsimp only
  have h1 := df15G0_fst_lt_m s m r hrm
  have h2 := df15Ak_le_r s m k r
  split_ifs <;> omega

private lemma df15Gk_zero_of_lt (s m k r : Nat) (hrs : r < s) (hsm : s < m)
    (hrk : r < m - k * s) :
    df15Gk s m k r = (0, 0) := by
  unfold df15Gk df15G0 df15Ak
  have hrm : r < m := by omega
  have hdiv : r / s = 0 := Nat.div_eq_of_lt hrs
  simp [hrm, hdiv, hrk]

private lemma df15F_block (s m b r : Nat) (hs : 0 < s) (hr : r < s + m) :
    df15F s m (b * (s + m) + r) =
      if b % 2 = 0 then
        ((b / 2) * (s + m) + (df15Gk s m (b / 2) r).1,
         (b / 2) * (s + m) + (df15Gk s m (b / 2) r).2)
      else
        ((b / 2 + 1) * (s + m) + (df15Gk s m (b / 2) r).2,
         (b / 2) * (s + m) + (df15Gk s m (b / 2) r).1) := by
  unfold df15F
  have hpos : 0 < s + m := by omega
  have hdiv : (b * (s + m) + r) / (s + m) = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : (b * (s + m) + r) % (s + m) = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  simp [hdiv, hmod]

private lemma df15Even_cand_l_le (s m k r : Nat) (hs : 0 < s) (hk : 1 ≤ k) (hkm : k * s ≤ m)
    (hndiv : m % s ≠ 0) (hrl : r < s + m) :
    (df15Gk s m (k - 1) r).1 ≤ (df15Gk s m k r).1 ∧
    ((df15Gk s m (k - 1) r).1 = (df15Gk s m k r).1 →
      (df15Gk s m (k - 1) r).2 = (df15Gk s m k r).2) := by
  have hmono := df15Ak_mono_k s m k r hs hk hkm
  unfold df15Gk
  dsimp only
  split_ifs with h1 h2 h2
  · exact ⟨hmono, fun _ => rfl⟩
  · omega
  · refine ⟨by omega, fun heq => ?_⟩
    have hrm : r < m := by
      by_contra hge
      have := df15Ak_ge_m s m k r hs hkm (by omega) hrl
      simp [df15G0, hge, this] at h2
    have hpos_ak : 0 < df15Ak s m k r := by omega
    have hne := df15Ak_ne_G0_fst s m k r hkm hndiv hrm hpos_ak
    omega
  · exact ⟨le_refl _, fun _ => rfl⟩

private lemma df15Even_cand_m_lt (s m k r : Nat) (hs : 0 < s) (hsm : s < m) (hk : 1 ≤ k) (hkm : k * s < m)
    (hndiv : m % s ≠ 0) (hrm : r < m) :
    (df15Gk s m (k - 1) (r + s)).1 ≤ s + (df15Gk s m k r).1 ∧
    ((df15Gk s m (k - 1) (r + s)).1 = s + (df15Gk s m k r).1 →
      (df15Gk s m (k - 1) (r + s)).2 = (df15Gk s m k r).2) ∧
    ((df15G0 s m r).1 < df15Ak s m k r →
      df15Gk s m (k - 1) (r + s) = (df15Ak s m k r + s, 0)) := by
  have hkm_le : k * s ≤ m := le_of_lt hkm
  have hak_pred := df15Ak_pred_add_s s m k r hs hk hkm_le
  by_cases hrs_m : r + s < m
  · have hg0_add := df15G0_add_s_lt s m r hs hrs_m
    have hsnd_le := df15G0_snd_le_fst s m r
    unfold df15Gk
    dsimp only
    rw [hg0_add, hak_pred]
    by_cases hrk : r < m - k * s
    · simp only [hrk, ↓reduceIte]
      have hak0 : df15Ak s m k r = 0 := by simp [df15Ak, hrk]
      simp only [hak0, Nat.not_lt_zero, ↓reduceIte]
      exact ⟨by omega, fun heq => by omega, fun h => False.elim h⟩
    · simp only [hrk, ↓reduceIte]
      have hpos_ak : 0 < df15Ak s m k r := by
        unfold df15Ak
        simp only [hrk, ↓reduceIte]
        omega
      have hne_g0 := df15Ak_ne_G0_fst s m k r hkm_le hndiv hrm hpos_ak
      split_ifs with h1 h2 h2
      · exact ⟨by omega, fun _ => rfl, fun _ => rfl⟩
      · omega
      · exact ⟨by omega, fun heq => by omega, fun h => by omega⟩
      · exact ⟨by omega, fun heq => by omega, fun h => by omega⟩
  · have hkm1 : (k - 1) * s ≤ m := by
      have : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
      omega
    have hgk_pred : df15Gk s m (k - 1) (r + s) = (m, 0) :=
      df15Gk_ge_m s m (k - 1) (r + s) hs hkm1 (by omega) (by omega)
    rw [hgk_pred]
    have hrk : ¬ (r < m - k * s) := by
      have : s ≤ k * s := Nat.le_mul_of_pos_left s hk
      omega
    have hak_eq : df15Ak s m k r + s = m := by
      have h1 := df15Ak_ge_m s m (k - 1) (r + s) hs hkm1 (by omega) (by omega)
      rw [hak_pred] at h1
      simp only [hrk, ↓reduceIte] at h1
      exact h1
    have hg0_lt := df15G0_fst_lt_m s m r hrm
    have hpos_ak : 0 < df15Ak s m k r := by omega
    have hne_g0 := df15Ak_ne_G0_fst s m k r hkm_le hndiv hrm hpos_ak
    unfold df15Gk
    dsimp only
    split_ifs with h1
    · exact ⟨by omega, fun _ => rfl, fun _ => Prod.ext hak_eq.symm rfl⟩
    · exact ⟨by omega, fun heq => by omega, fun h => by omega⟩

private lemma df15Even_cand_s_ge (s m k r : Nat) (hs : 0 < s) (hsm : s < m) (hkm : k * s ≤ m)
    (hrs : s ≤ r) (hrl : r < s + m) :
    s + (df15Gk s m k (r - s)).2 ≤ (df15Gk s m k r).1 ∧
    (s + (df15Gk s m k (r - s)).2 = (df15Gk s m k r).1 →
      (df15Gk s m k (r - s)).1 = (df15Gk s m k r).2) := by
  by_cases hrm : r < m
  · have hsub_g0 := df15G0_sub_s s m r hs hrs hrm
    by_cases hgt : (df15G0 s m (r - s)).1 < df15Ak s m k (r - s)
    · have hgk_sub : df15Gk s m k (r - s) = (df15Ak s m k (r - s), 0) := by
        unfold df15Gk; simp [hgt]
      rw [hgk_sub]
      have hrk_sub : m - k * s ≤ r - s := by
        by_contra hlt'
        push Not at hlt'
        simp [df15Ak, hlt'] at hgt
      have hak_add : df15Ak s m k r = df15Ak s m k (r - s) + s := by
        have := df15Ak_add_s s m k (r - s) hs hrk_sub
        simpa [Nat.sub_add_cancel hrs] using this
      have hpos_sub : 0 < df15Ak s m k (r - s) := by omega
      have hlt_r : s < (df15Gk s m k r).1 := by
        unfold df15Gk; dsimp only; split_ifs <;> omega
      exact ⟨by omega, fun heq => by omega⟩
    · have hgk_sub : df15Gk s m k (r - s) = df15G0 s m (r - s) := by
        unfold df15Gk; simp [hgt]
      rw [hgk_sub]
      have h1 : s + (df15G0 s m (r - s)).2 = (df15G0 s m r).1 := congrArg Prod.fst hsub_g0
      have h2 : (df15G0 s m (r - s)).1 = (df15G0 s m r).2 := congrArg Prod.snd hsub_g0
      rw [h1, h2]
      unfold df15Gk; dsimp only
      split_ifs <;> exact ⟨by omega, fun heq => by omega⟩
  · rw [df15Gk_ge_m s m k r hs hkm (by omega) hrl]
    have hsub_rm : r - s < m := by omega
    have hlt_m : s + (df15Gk s m k (r - s)).2 < m := by
      unfold df15Gk; dsimp only
      split_ifs
      · exact hsm
      · by_cases hrs' : r - s < s
        · have hdiv : (r - s) / s = 0 := Nat.div_eq_of_lt hrs'
          simp [df15G0, hsub_rm, hdiv, hsm]
        · have hsum := df15G0_sum_le s m (r - s) hsub_rm
          have hle : s * ((r - s) / s) ≤ r - s := Nat.mul_div_le (r - s) s
          have h1 : 1 ≤ (r - s) / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
          have h2 : s ≤ (df15G0 s m (r - s)).1 := by
            simp only [df15G0, hsub_rm, ↓reduceIte]
            exact Nat.le_mul_of_pos_right s (by omega)
          omega
    exact ⟨by omega, fun heq => by omega⟩

private lemma df15Odd_cand_m_lt (s m k r : Nat) (hs : 0 < s) (hkm : k * s ≤ m) (hrm : r < m) :
    (df15Gk s m k (r + s)).2 ≤ s + (df15Gk s m k r).2 ∧
    ((df15Gk s m k (r + s)).2 = s + (df15Gk s m k r).2 →
      (df15Gk s m k (r + s)).1 = (df15Gk s m k r).1) := by
  by_cases hrs_m : r + s < m
  · have hg0_add := df15G0_add_s_lt s m r hs hrs_m
    by_cases hgt_add : (df15G0 s m (r + s)).1 < df15Ak s m k (r + s)
    · have h1 : df15Gk s m k (r + s) = (df15Ak s m k (r + s), 0) := by
        unfold df15Gk; simp [hgt_add]
      rw [h1]
      exact ⟨by omega, fun heq => by omega⟩
    · have h1 : df15Gk s m k (r + s) = df15G0 s m (r + s) := by
        unfold df15Gk; simp [hgt_add]
      rw [h1, hg0_add]
      have hdiff : (df15G0 s m r).1 ≤ s + (df15G0 s m r).2 := by
        simp only [df15G0, hrm, ↓reduceIte]
        have hq : (r / s + 1) / 2 ≤ 1 + r / s / 2 := by omega
        have hmul := Nat.mul_le_mul_left s hq
        linarith
      by_cases hgt_r : (df15G0 s m r).1 < df15Ak s m k r
      · have hrk : m - k * s ≤ r := by
          by_contra hlt'
          push Not at hlt'
          simp [df15Ak, hlt'] at hgt_r
        have hak_add := df15Ak_add_s s m k r hs hrk
        have hsnd_le := df15G0_snd_le_fst s m r
        rw [hg0_add] at hgt_add
        omega
      · have h2 : df15Gk s m k r = df15G0 s m r := by
          unfold df15Gk; simp [hgt_r]
        rw [h2]
        exact ⟨hdiff, fun heq => by omega⟩
  · rw [df15Gk_ge_m s m k (r + s) hs hkm (by omega) (by omega)]
    exact ⟨by omega, fun heq => by omega⟩

private lemma df15Outcome_eq_F (s m l n : Nat) (hs : 0 < s) (hsm : s < m) (hl : l = s + m)
    (hn1 : n * s < m) (hn2 : m < (n + 1) * s) (friendly : Bool) :
    ∀ h : Nat, h < (n + 2) * m + n * l → df15Outcome [s, m, l] friendly h = df15F s m h := by
  have hndiv : m % s ≠ 0 := by
    intro h0
    have hq : m = s * (m / s) + m % s := (Nat.div_add_mod m s).symm
    have h1 : n < m / s := by nlinarith
    have h2 : m / s < n + 1 := by nlinarith
    omega
  have hrem_lt : m - n * s < s := by
    have : (n + 1) * s = n * s + s := by ring
    omega
  have hfh : (n + 2) * m + n * l = 2 * n * l + m + (m - n * s) := by
    have h0 : (n + 2) * m = n * m + 2 * m := by ring
    have h1 : 2 * n * l = 2 * (n * s) + 2 * (n * m) := by rw [hl]; ring
    have h2 : n * l = n * s + n * m := by rw [hl]; ring
    have h3 : n * s ≤ m := le_of_lt hn1
    omega
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hlt
    cases h with
    | zero =>
      rw [df15Outcome_zero]
      unfold df15F df15Gk df15G0 df15Ak
      simp [show 0 < m by omega]
    | succ h =>
      rw [df15Outcome_succ]
      by_cases hlt_s : h + 1 < s
      · have hfilt : ([s, m, l].filter (fun mv => decide (0 < mv ∧ mv ≤ h + 1))) = [] := by
          simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
          have h1 : ¬ (0 < s ∧ s ≤ h + 1) := by omega
          have h2 : ¬ (0 < m ∧ m ≤ h + 1) := by omega
          have h3 : ¬ (0 < l ∧ l ≤ h + 1) := by omega
          simp [h1, h2, h3]
        rw [hfilt]
        simp only [List.map_nil, List.foldl_nil]
        unfold df15F
        have hdiv_l : (h + 1) / (s + m) = 0 := Nat.div_eq_of_lt (by omega)
        have hmod_l : (h + 1) % (s + m) = h + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hdiv_l, hmod_l, Nat.zero_div, Nat.zero_mod, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        exact (df15Gk_zero_of_lt s m 0 (h + 1) hlt_s hsm (by omega)).symm
      · set H := h + 1 with hH_def
        have hHs : s ≤ H := by omega
        set b := H / l with hb_def
        set r := H % l with hr_def
        have hH_eq : H = b * l + r := by
          have hdm := Nat.div_add_mod H l
          rw [← hb_def, ← hr_def, Nat.mul_comm l b] at hdm
          exact hdm.symm
        have hrl : r < l := Nat.mod_lt H (by omega)
        have hrl' : r < s + m := by omega
        have hb_le : b ≤ 2 * n := by
          have hlt2 : H < (2 * n + 1) * l := by
            have : (2 * n + 1) * l = 2 * n * l + s + m := by rw [hl]; ring
            omega
          have : H / l < 2 * n + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt2
          omega
        set k := b / 2 with hk_def
        have hkn : k ≤ n := by omega
        have hkm_lt : k * s < m := by
          have : k * s ≤ n * s := Nat.mul_le_mul_right s hkn
          omega
        have hkm : k * s ≤ m := le_of_lt hkm_lt
        have hF_eval : ∀ x : Nat, x < H → df15Outcome [s, m, l] friendly x = df15F s m x :=
          fun x hx => ih x hx (by omega)
        by_cases hb0 : b = 0
        · have hHr : H = r := by rw [hH_eq, hb0]; simp
          have hF_H : df15F s m H = df15G0 s m r := by
            unfold df15F
            have hdiv : H / (s + m) = 0 := by rw [← hl]; exact hb0
            have hmod : H % (s + m) = r := by rw [← hl]
            simp only [hdiv, hmod, Nat.zero_div, Nat.zero_mod, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
            by_cases hrm : r < m
            · unfold df15Gk
              have hak : df15Ak s m 0 r = 0 := by simp [df15Ak, hrm]
              simp [hak]
            · rw [df15Gk_ge_m s m 0 r hs (by simp) (by omega) hrl']
              simp [df15G0, hrm]
          rw [hF_H]
          by_cases hrm : r < m
          · have hfilt : ([s, m, l].filter (fun mv => decide (0 < mv ∧ mv ≤ H))) = [s] := by
              simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
              have h1 : 0 < s ∧ s ≤ H := ⟨hs, hHs⟩
              have h2 : ¬ (0 < m ∧ m ≤ H) := by omega
              have h3 : ¬ (0 < l ∧ l ≤ H) := by omega
              simp [h1, h2, h3]
            rw [hfilt]
            simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
            rw [hF_eval (H - s) (by omega)]
            have hF_sub : df15F s m (H - s) = df15G0 s m (r - s) := by
              unfold df15F
              have hdiv : (H - s) / (s + m) = 0 := Nat.div_eq_of_lt (by omega)
              have hmod : (H - s) % (s + m) = r - s := by rw [hHr]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hdiv, hmod, Nat.zero_div, Nat.zero_mod, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
              unfold df15Gk
              have hak : df15Ak s m 0 (r - s) = 0 := by simp [df15Ak, show r - s < m by omega]
              simp [hak]
            rw [hF_sub, df15G0_sub_s s m r hs (by omega) hrm]
            have hpos : 0 < (df15G0 s m r).1 := by
              simp only [df15G0, hrm, ↓reduceIte]
              have : 1 ≤ r / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
              exact Nat.mul_pos hs (by omega)
            unfold df15Choose
            simp [hpos]
          · have hfilt : ([s, m, l].filter (fun mv => decide (0 < mv ∧ mv ≤ H))) = [s, m] := by
              simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
              have h1 : 0 < s ∧ s ≤ H := ⟨hs, hHs⟩
              have h2 : 0 < m ∧ m ≤ H := ⟨by omega, by omega⟩
              have h3 : ¬ (0 < l ∧ l ≤ H) := by omega
              simp [h1, h2, h3]
            rw [hfilt]
            have hg0_r : df15G0 s m r = (m, 0) := by simp [df15G0, hrm]
            rw [hg0_r]
            have hF_s : df15Outcome [s, m, l] friendly (H - s) = df15G0 s m (r - s) := by
              rw [hF_eval (H - s) (by omega)]
              unfold df15F
              have hdiv : (H - s) / (s + m) = 0 := Nat.div_eq_of_lt (by omega)
              have hmod : (H - s) % (s + m) = r - s := by rw [hHr]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hdiv, hmod, Nat.zero_div, Nat.zero_mod, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
              unfold df15Gk
              have hak : df15Ak s m 0 (r - s) = 0 := by simp [df15Ak, show r - s < m by omega]
              simp [hak]
            have hF_m : df15Outcome [s, m, l] friendly (H - m) = (0, 0) := by
              rw [hF_eval (H - m) (by omega)]
              unfold df15F
              have hdiv : (H - m) / (s + m) = 0 := Nat.div_eq_of_lt (by omega)
              have hmod : (H - m) % (s + m) = r - m := by rw [hHr]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hdiv, hmod, Nat.zero_div, Nat.zero_mod, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
              exact df15Gk_zero_of_lt s m 0 (r - m) (by omega) hsm (by omega)
            have hlt_m : s + (df15G0 s m (r - s)).2 < m := by
              have hrm' : r - s < m := by omega
              by_cases hrs' : r - s < s
              · have hdiv : (r - s) / s = 0 := Nat.div_eq_of_lt hrs'
                simp [df15G0, hrm', hdiv, hsm]
              · have hsum := df15G0_sum_le s m (r - s) hrm'
                have hle : s * ((r - s) / s) ≤ r - s := Nat.mul_div_le (r - s) s
                have h1 : 1 ≤ (r - s) / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
                have h2 : s ≤ (df15G0 s m (r - s)).1 := by
                  simp only [df15G0, hrm', ↓reduceIte]
                  exact Nat.le_mul_of_pos_right s (by omega)
                omega
            simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hF_s, hF_m]
            unfold df15Choose
            simp [hs, hlt_m]
        · have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
          have hl_le : l ≤ H := by nlinarith
          have hfilt : ([s, m, l].filter (fun mv => decide (0 < mv ∧ mv ≤ H))) = [s, m, l] := by
            simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
            have h1 : 0 < s ∧ s ≤ H := ⟨hs, by omega⟩
            have h2 : 0 < m ∧ m ≤ H := ⟨by omega, by omega⟩
            have h3 : 0 < l ∧ l ≤ H := ⟨by omega, hl_le⟩
            simp [h1, h2, h3]
          rw [hfilt, hH_eq]
          have hF_H : df15F s m (b * l + r) =
              if b % 2 = 0 then (k * l + (df15Gk s m k r).1, k * l + (df15Gk s m k r).2)
              else ((k + 1) * l + (df15Gk s m k r).2, k * l + (df15Gk s m k r).1) := by
            rw [hl]; exact df15F_block s m b r hs hrl'
          rw [hF_H]
          by_cases hb_even : b % 2 = 0
          · -- EVEN BLOCK: b = 2 * k, 1 <= k <= n
            have hk_pos : 1 ≤ k := by rw [hk_def]; omega
            simp only [hb_even, ↓reduceIte]
            set best := (k * l + (df15Gk s m k r).1, k * l + (df15Gk s m k r).2)
            have hbest_pos : 0 < best.1 := by
              have : 0 < k * l := Nat.mul_pos (by omega) (by omega)
              dsimp [best]; omega
            have hkl_step : (k - 1) * l + l = k * l := by
              have : k = (k - 1) + 1 := by omega
              conv_rhs => rw [this]
              ring
            have hkl_sm : (k - 1) * l + s + m = k * l := by omega
            have hbl_step : b * l = (2 * (k - 1) + 1) * l + l := by
              have : b = (2 * (k - 1) + 1) + 1 := by omega
              rw [this]; ring
            have hcand_l :
                (let c := df15Outcome [s, m, l] friendly (b * l + r - l); (l + c.2, c.1)) =
                  (k * l + (df15Gk s m (k - 1) r).1, k * l + (df15Gk s m (k - 1) r).2) := by
              have hsub : b * l + r - l = (2 * (k - 1) + 1) * l + r := by omega
              rw [hF_eval _ (by omega), hsub, hl, df15F_block s m (2 * (k - 1) + 1) r hs hrl', ← hl]
              have hodd : (2 * (k - 1) + 1) % 2 = 1 := by omega
              have hdiv2 : (2 * (k - 1) + 1) / 2 = k - 1 := by omega
              have hk1 : k - 1 + 1 = k := by omega
              simp only [hodd, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hdiv2, hk1]
              exact Prod.ext (by omega) rfl
            have hcand_l_le :
                (k * l + (df15Gk s m (k - 1) r).1) ≤ best.1 ∧
                (k * l + (df15Gk s m (k - 1) r).1 = best.1 →
                  k * l + (df15Gk s m (k - 1) r).2 = best.2) := by
              have h := df15Even_cand_l_le s m k r hs hk_pos hkm hndiv hrl'
              dsimp [best]; exact ⟨by omega, fun heq => by have := h.2 (by omega); omega⟩
            have hcand_m_prop :
                let cm := (let c := df15Outcome [s, m, l] friendly (b * l + r - m); (m + c.2, c.1))
                cm.1 ≤ best.1 ∧ (cm.1 = best.1 → cm.2 = best.2) ∧
                ((df15G0 s m r).1 < df15Ak s m k r → cm = best) := by
              by_cases hrm : r < m
              · have hsub : b * l + r - m = (2 * (k - 1) + 1) * l + (r + s) := by omega
                have hcm_eq :
                    (m + (df15Outcome [s, m, l] friendly (b * l + r - m)).2, (df15Outcome [s, m, l] friendly (b * l + r - m)).1) =
                      (m + (k - 1) * l + (df15Gk s m (k - 1) (r + s)).1,
                       k * l + (df15Gk s m (k - 1) (r + s)).2) := by
                  rw [hF_eval _ (by omega), hsub, hl, df15F_block s m (2 * (k - 1) + 1) (r + s) hs (by omega), ← hl]
                  have hodd : (2 * (k - 1) + 1) % 2 = 1 := by omega
                  have hdiv2 : (2 * (k - 1) + 1) / 2 = k - 1 := by omega
                  have hk1 : k - 1 + 1 = k := by omega
                  simp only [hodd, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hdiv2, hk1]
                  exact Prod.ext (by omega) rfl
                have hcm1 := congrArg Prod.fst hcm_eq; have hcm2 := congrArg Prod.snd hcm_eq; dsimp only at hcm1 hcm2 ⊢; rw [hcm1, hcm2]
                have h := df15Even_cand_m_lt s m k r hs hsm hk_pos hkm_lt hndiv hrm
                dsimp [best]
                refine ⟨by omega, fun heq => by have := h.2.1 (by omega); omega, fun hlt' => ?_⟩
                rw [h.2.2 hlt']
                have hgk_eq : df15Gk s m k r = (df15Ak s m k r, 0) := by unfold df15Gk; simp [hlt']
                rw [hgk_eq]
                exact Prod.ext (by omega) rfl
              · have hsub : b * l + r - m = b * l + (r - m) := by omega
                have hr_sub_k : r - m < m - k * s := by
                  by_cases hkn_eq : k = n
                  · have hb2n : b = 2 * n := by omega
                    have hbl2n : b * l = 2 * n * l := by rw [hb2n]
                    rw [hkn_eq]
                    omega
                  · have : (k + 1) * s ≤ n * s := Nat.mul_le_mul_right s (by omega)
                    have : (k + 1) * s = k * s + s := by ring
                    omega
                have hcm_eq :
                    (m + (df15Outcome [s, m, l] friendly (b * l + r - m)).2, (df15Outcome [s, m, l] friendly (b * l + r - m)).1) =
                      (k * l + m, k * l) := by
                  rw [hF_eval _ (by omega), hsub, hl, df15F_block s m b (r - m) hs (by omega), ← hl]
                  simp only [hb_even, ↓reduceIte, ← hk_def]
                  rw [df15Gk_zero_of_lt s m k (r - m) (by omega) hsm hr_sub_k]
                  exact Prod.ext (by omega) (by omega)
                have hcm1 := congrArg Prod.fst hcm_eq; have hcm2 := congrArg Prod.snd hcm_eq; dsimp only at hcm1 hcm2 ⊢; rw [hcm1, hcm2]
                dsimp [best]
                rw [df15Gk_ge_m s m k r hs hkm (by omega) hrl']
                exact ⟨by omega, fun _ => by omega, fun hlt' => by
                  have hg0 : df15G0 s m r = (m, 0) := by simp [df15G0, hrm]
                  have hak := df15Ak_ge_m s m k r hs hkm (by omega) hrl'
                  rw [hg0, hak] at hlt'; omega⟩
            have hcand_s_le :
                let cs := (let c := df15Outcome [s, m, l] friendly (b * l + r - s); (s + c.2, c.1))
                cs.1 ≤ best.1 ∧ (cs.1 = best.1 → cs.2 = best.2) := by
              by_cases hrs : r < s
              · have hsub : b * l + r - s = (2 * (k - 1) + 1) * l + (r + m) := by omega
                have hcs_eq :
                    (s + (df15Outcome [s, m, l] friendly (b * l + r - s)).2, (df15Outcome [s, m, l] friendly (b * l + r - s)).1) =
                      (k * l, k * l) := by
                  rw [hF_eval _ (by omega), hsub, hl, df15F_block s m (2 * (k - 1) + 1) (r + m) hs (by omega), ← hl]
                  have hodd : (2 * (k - 1) + 1) % 2 = 1 := by omega
                  have hdiv2 : (2 * (k - 1) + 1) / 2 = k - 1 := by omega
                  have hk1 : k - 1 + 1 = k := by omega
                  have hkm1 : (k - 1) * s ≤ m := by
                    have : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
                    omega
                  simp only [hodd, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hdiv2, hk1]
                  rw [df15Gk_ge_m s m (k - 1) (r + m) hs hkm1 (by omega) (by omega)]
                  exact Prod.ext (by omega) (by omega)
                have hcs1 := congrArg Prod.fst hcs_eq; have hcs2 := congrArg Prod.snd hcs_eq; dsimp only at hcs1 hcs2 ⊢; rw [hcs1, hcs2]
                dsimp [best]
                refine ⟨by omega, fun heq => ?_⟩
                have hfst0 : (df15Gk s m k r).1 = 0 := by omega
                have hsnd0 : (df15Gk s m k r).2 = 0 := by
                  unfold df15Gk at hfst0 ⊢; dsimp only at hfst0 ⊢
                  split_ifs at hfst0 ⊢
                  · rfl
                  · have := df15G0_snd_le_fst s m r; omega
                omega
              · have hsub : b * l + r - s = b * l + (r - s) := by omega
                have hcs_eq :
                    (s + (df15Outcome [s, m, l] friendly (b * l + r - s)).2, (df15Outcome [s, m, l] friendly (b * l + r - s)).1) =
                      (k * l + (s + (df15Gk s m k (r - s)).2),
                       k * l + (df15Gk s m k (r - s)).1) := by
                  rw [hF_eval _ (by omega), hsub, hl, df15F_block s m b (r - s) hs (by omega), ← hl]
                  simp only [hb_even, ↓reduceIte, ← hk_def]
                  exact Prod.ext (by omega) rfl
                have hcs1 := congrArg Prod.fst hcs_eq; have hcs2 := congrArg Prod.snd hcs_eq; dsimp only at hcs1 hcs2 ⊢; rw [hcs1, hcs2]
                have h := df15Even_cand_s_ge s m k r hs hsm hkm (by omega) hrl'
                dsimp [best]; exact ⟨by omega, fun heq => by have := h.2 (by omega); omega⟩
            apply df15Foldl_eq_best friendly best _ hbest_pos
            · by_cases hgt : (df15G0 s m r).1 < df15Ak s m k r
              · simp only [List.map_cons, List.mem_cons]
                right; left; exact (hcand_m_prop.2.2 hgt).symm
              · have hcl_eq :
                    (let c := df15Outcome [s, m, l] friendly (b * l + r - l); (l + c.2, c.1)) = best := by
                  rw [hcand_l]
                  have hmono := df15Ak_mono_k s m k r hs hk_pos hkm
                  have hgk_eq : df15Gk s m (k - 1) r = df15Gk s m k r := by
                    unfold df15Gk
                    have h1 : ¬ ((df15G0 s m r).1 < df15Ak s m (k - 1) r) := by omega
                    simp [hgt, h1]
                  rw [hgk_eq]
                simp only [List.map_cons, List.mem_cons]
                right; right; left; exact hcl_eq.symm
            · intro p hp
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl
              · exact hcand_s_le
              · exact ⟨hcand_m_prop.1, hcand_m_prop.2.1⟩
              · rw [hcand_l]; exact hcand_l_le
          · -- ODD BLOCK: b = 2 * k + 1, 0 <= k < n
            have hkn_lt : k < n := by omega
            have hb_eq : b = 2 * k + 1 := by omega
            simp only [hb_even, ↓reduceIte]
            set best := ((k + 1) * l + (df15Gk s m k r).2, k * l + (df15Gk s m k r).1)
            have hbest_pos : 0 < best.1 := by
              have : 0 < (k + 1) * l := Nat.mul_pos (by omega) (by omega)
              dsimp [best]; omega
            have hkl_step : (k + 1) * l = k * l + l := by ring
            have hbl_step : b * l = (2 * k) * l + l := by rw [hb_eq]; ring
            have hcand_l :
                (let c := df15Outcome [s, m, l] friendly (b * l + r - l); (l + c.2, c.1)) = best := by
              have hsub : b * l + r - l = (2 * k) * l + r := by omega
              rw [hF_eval _ (by omega), hsub, hl, df15F_block s m (2 * k) r hs hrl', ← hl]
              have hev : (2 * k) % 2 = 0 := by omega
              have hdiv2 : (2 * k) / 2 = k := by omega
              simp only [hev, ↓reduceIte, hdiv2]
              dsimp [best]; exact Prod.ext (by omega) rfl
            have hcand_m_le :
                let cm := (let c := df15Outcome [s, m, l] friendly (b * l + r - m); (m + c.2, c.1))
                cm.1 ≤ best.1 ∧ (cm.1 = best.1 → cm.2 = best.2) := by
              by_cases hrm : r < m
              · have hsub : b * l + r - m = (2 * k) * l + (r + s) := by omega
                have hcm_eq :
                    (m + (df15Outcome [s, m, l] friendly (b * l + r - m)).2, (df15Outcome [s, m, l] friendly (b * l + r - m)).1) =
                      (m + k * l + (df15Gk s m k (r + s)).2, k * l + (df15Gk s m k (r + s)).1) := by
                  rw [hF_eval _ (by omega), hsub, hl, df15F_block s m (2 * k) (r + s) hs (by omega), ← hl]
                  have hev : (2 * k) % 2 = 0 := by omega
                  have hdiv2 : (2 * k) / 2 = k := by omega
                  simp only [hev, ↓reduceIte, hdiv2]
                  exact Prod.ext (by omega) rfl
                have hcm1 := congrArg Prod.fst hcm_eq; have hcm2 := congrArg Prod.snd hcm_eq; dsimp only at hcm1 hcm2 ⊢; rw [hcm1, hcm2]
                have h := df15Odd_cand_m_lt s m k r hs hkm hrm
                dsimp [best]; exact ⟨by omega, fun heq => by have := h.2 (by omega); omega⟩
              · have hsub : b * l + r - m = b * l + (r - m) := by omega
                have hr_sub_k : r - m < m - k * s := by
                  have : (k + 1) * s ≤ n * s := Nat.mul_le_mul_right s (by omega)
                  have : (k + 1) * s = k * s + s := by ring
                  omega
                have hcm_eq :
                    (m + (df15Outcome [s, m, l] friendly (b * l + r - m)).2, (df15Outcome [s, m, l] friendly (b * l + r - m)).1) =
                      (m + k * l, (k + 1) * l) := by
                  rw [hF_eval _ (by omega), hsub, hl, df15F_block s m b (r - m) hs (by omega), ← hl]
                  simp only [hb_even, ↓reduceIte, ← hk_def]
                  rw [df15Gk_zero_of_lt s m k (r - m) (by omega) hsm hr_sub_k]
                  exact Prod.ext (by omega) (by omega)
                have hcm1 := congrArg Prod.fst hcm_eq; have hcm2 := congrArg Prod.snd hcm_eq; dsimp only at hcm1 hcm2 ⊢; rw [hcm1, hcm2]
                dsimp [best]; exact ⟨by omega, fun heq => by omega⟩
            have hcand_s_le :
                let cs := (let c := df15Outcome [s, m, l] friendly (b * l + r - s); (s + c.2, c.1))
                cs.1 ≤ best.1 ∧ (cs.1 = best.1 → cs.2 = best.2) := by
              by_cases hrs : r < s
              · have hsub : b * l + r - s = (2 * k) * l + (r + m) := by omega
                have hcs_eq :
                    (s + (df15Outcome [s, m, l] friendly (b * l + r - s)).2, (df15Outcome [s, m, l] friendly (b * l + r - s)).1) =
                      (s + k * l, k * l + m) := by
                  rw [hF_eval _ (by omega), hsub, hl, df15F_block s m (2 * k) (r + m) hs (by omega), ← hl]
                  have hev : (2 * k) % 2 = 0 := by omega
                  have hdiv2 : (2 * k) / 2 = k := by omega
                  simp only [hev, ↓reduceIte, hdiv2]
                  rw [df15Gk_ge_m s m k (r + m) hs hkm (by omega) (by omega)]
                  exact Prod.ext (by omega) rfl
                have hcs1 := congrArg Prod.fst hcs_eq; have hcs2 := congrArg Prod.snd hcs_eq; dsimp only at hcs1 hcs2 ⊢; rw [hcs1, hcs2]
                dsimp [best]; exact ⟨by omega, fun heq => by omega⟩
              · have hsub : b * l + r - s = b * l + (r - s) := by omega
                have hcs_eq :
                    (s + (df15Outcome [s, m, l] friendly (b * l + r - s)).2, (df15Outcome [s, m, l] friendly (b * l + r - s)).1) =
                      (s + k * l + (df15Gk s m k (r - s)).1,
                       (k + 1) * l + (df15Gk s m k (r - s)).2) := by
                  rw [hF_eval _ (by omega), hsub, hl, df15F_block s m b (r - s) hs (by omega), ← hl]
                  simp only [hb_even, ↓reduceIte, ← hk_def]
                  exact Prod.ext (by omega) rfl
                have hcs1 := congrArg Prod.fst hcs_eq; have hcs2 := congrArg Prod.snd hcs_eq; dsimp only at hcs1 hcs2 ⊢; rw [hcs1, hcs2]
                have hlt_m := df15Gk_lt_m_fst_lt s m k (r - s) (by omega)
                dsimp [best]; exact ⟨by omega, fun heq => by omega⟩
            apply df15Foldl_eq_best friendly best _ hbest_pos
            · simp only [List.map_cons, List.mem_cons]
              right; right; left; exact hcand_l.symm
            · intro p hp
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl
              · exact hcand_s_le
              · exact hcand_m_le
              · rw [hcand_l]; exact ⟨le_refl _, fun _ => rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro small middle large hsmall hsm hml hlarge
  change ((∃ heap : Nat, df15Outcome [small, middle, large] true heap ≠
      df15Outcome [small, middle, large] false heap) ↔ ¬ (small ∣ middle)) ∧
    ∀ n : Nat, n * small < middle → middle < (n + 1) * small →
      let firstHeap := (n + 2) * middle + n * large
      (df15Outcome [small, middle, large] true firstHeap ≠
        df15Outcome [small, middle, large] false firstHeap) ∧
      ∀ heap : Nat, heap < firstHeap →
        ¬ (df15Outcome [small, middle, large] true heap ≠
          df15Outcome [small, middle, large] false heap)
  have hmain : ∀ n : Nat, n * small < middle → middle < (n + 1) * small →
      let firstHeap := (n + 2) * middle + n * large
      (df15Outcome [small, middle, large] true firstHeap ≠
        df15Outcome [small, middle, large] false firstHeap) ∧
      ∀ heap : Nat, heap < firstHeap →
        ¬ (df15Outcome [small, middle, large] true heap ≠
          df15Outcome [small, middle, large] false heap) := by
    intro n hn1 hn2
    dsimp only
    set fh := (n + 2) * middle + n * large with hfh_def
    have hlt_eq : ∀ (friendly : Bool) (h : Nat), h < fh →
        df15Outcome [small, middle, large] friendly h = df15F small middle h :=
      fun friendly h hh => df15Outcome_eq_F small middle large n hsmall hsm hlarge hn1 hn2 friendly h hh
    have hno_early : ∀ heap : Nat, heap < fh →
        ¬ (df15Outcome [small, middle, large] true heap ≠
          df15Outcome [small, middle, large] false heap) := by
      intro heap hh hne
      apply hne
      rw [hlt_eq true heap hh, hlt_eq false heap hh]
    refine ⟨?_, hno_early⟩
    have hrem_pos : 0 < middle - n * small := by omega
    have hrem_lt : middle - n * small < small := by
      have : (n + 1) * small = n * small + small := by ring
      omega
    have hfh_eq : fh = 2 * n * large + middle + (middle - n * small) := by
      have h0 : (n + 2) * middle = n * middle + 2 * middle := by ring
      have h1 : 2 * n * large = 2 * (n * small) + 2 * (n * middle) := by rw [hlarge]; ring
      have h2 : n * large = n * small + n * middle := by rw [hlarge]; ring
      have h3 : n * small ≤ middle := le_of_lt hn1
      omega
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      simp at hn2
      omega
    have hfilt : ([small, middle, large].filter (fun mv => decide (0 < mv ∧ mv ≤ fh))) =
        [small, middle, large] := by
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
      have h1 : 0 < small ∧ small ≤ fh := ⟨hsmall, by omega⟩
      have h2 : 0 < middle ∧ middle ≤ fh := ⟨by omega, by omega⟩
      have h3 : 0 < large ∧ large ≤ fh := ⟨by omega, by
        have : large ≤ 2 * n * large := Nat.le_mul_of_pos_left large (by omega)
        omega⟩
      simp [h1, h2, h3]
    have hc_m : ∀ friendly : Bool,
        (let c := df15Outcome [small, middle, large] friendly (fh - middle); (middle + c.2, c.1)) =
          (n * large + middle, n * large + (middle - n * small)) := by
      intro friendly
      rw [hlt_eq friendly (fh - middle) (by omega)]
      have hsub : fh - middle = (2 * n) * large + (middle - n * small) := by omega
      rw [hsub, hlarge, df15F_block small middle (2 * n) (middle - n * small) hsmall (by omega), ← hlarge]
      have hev : (2 * n) % 2 = 0 := by omega
      have hdiv2 : (2 * n) / 2 = n := by omega
      simp only [hev, ↓reduceIte, hdiv2]
      have hgk : df15Gk small middle n (middle - n * small) = (middle - n * small, 0) := by
        unfold df15Gk df15G0 df15Ak
        have hlt_m : middle - n * small < middle := by omega
        have hdiv0 : (middle - n * small) / small = 0 := Nat.div_eq_of_lt hrem_lt
        simp [hlt_m, hdiv0, hrem_pos]
      rw [hgk]
      exact Prod.ext (by omega) rfl
    have hc_l : ∀ friendly : Bool,
        (let c := df15Outcome [small, middle, large] friendly (fh - large); (large + c.2, c.1)) =
          (n * large + middle, n * large) := by
      intro friendly
      rw [hlt_eq friendly (fh - large) (by omega)]
      have hsub : fh - large = (2 * (n - 1) + 1) * large + (middle + (middle - n * small)) := by
        have : 2 * n * large = (2 * (n - 1) + 1) * large + large := by
          have : 2 * n = (2 * (n - 1) + 1) + 1 := by omega
          rw [this]; ring
        omega
      rw [hsub, hlarge, df15F_block small middle (2 * (n - 1) + 1) (middle + (middle - n * small)) hsmall (by omega), ← hlarge]
      have hodd : (2 * (n - 1) + 1) % 2 = 1 := by omega
      have hdiv2 : (2 * (n - 1) + 1) / 2 = n - 1 := by omega
      have hn1' : n - 1 + 1 = n := by omega
      have hnm1 : (n - 1) * small ≤ middle := by
        have : (n - 1) * small ≤ n * small := Nat.mul_le_mul_right small (by omega)
        omega
      simp only [hodd, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hdiv2, hn1']
      rw [df15Gk_ge_m small middle (n - 1) (middle + (middle - n * small)) hsmall hnm1 (by omega) (by omega)]
      have hkl : large + ((n - 1) * large + middle) = n * large + middle := by
        have hnl : (n - 1) * large + large = n * large := by
          have : n = (n - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring
        omega
      exact Prod.ext hkl (by omega)
    have hc_s_lt : ∀ friendly : Bool,
        (let c := df15Outcome [small, middle, large] friendly (fh - small); small + c.2) <
          n * large + middle := by
      intro friendly
      rw [hlt_eq friendly (fh - small) (by omega)]
      have hsub : fh - small = (2 * n) * large + (middle + (middle - n * small) - small) := by omega
      rw [hsub, hlarge, df15F_block small middle (2 * n) (middle + (middle - n * small) - small) hsmall (by omega), ← hlarge]
      have hev : (2 * n) % 2 = 0 := by omega
      have hdiv2 : (2 * n) / 2 = n := by omega
      simp only [hev, ↓reduceIte, hdiv2]
      set r' := middle + (middle - n * small) - small
      have hr'_lt : r' < middle := by omega
      have hsnd0 : (df15Gk small middle n r').2 = 0 := by
        unfold df15Gk; dsimp only
        split_ifs with hlt_ak
        · rfl
        · have hns : n * small = (n - 1) * small + small := by
            have : n = (n - 1) + 1 := by omega
            conv_lhs => rw [this]
            ring
          have hak_ge : middle - small ≤ df15Ak small middle n r' := by
            unfold df15Ak
            have hnot : ¬ (r' < middle - n * small) := by omega
            simp only [hnot, ↓reduceIte]
            have hge : (n - 1) * small ≤ r' - (middle - n * small) := by omega
            have hdiv : n - 1 ≤ (r' - (middle - n * small)) / small :=
              (Nat.le_div_iff_mul_le hsmall).mpr hge
            have hmul : (n - 1) * small ≤ (r' - (middle - n * small)) / small * small :=
              Nat.mul_le_mul_right small hdiv
            omega
          by_contra hsnd_ne
          have hsum := df15G0_sum_le small middle r' hr'_lt
          have hle : small * (r' / small) ≤ r' := Nat.mul_div_le r' small
          have hsnd_ge : small ≤ (df15G0 small middle r').2 := by
            simp only [df15G0, hr'_lt, ↓reduceIte] at hsnd_ne ⊢
            have : 1 ≤ r' / small / 2 :=
              Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hsnd_ne; simp at hsnd_ne)
            exact Nat.le_mul_of_pos_right small (by omega)
          omega
      rw [hsnd0]
      omega
    have heval_fh : ∀ friendly : Bool,
        df15Outcome [small, middle, large] friendly fh =
          if friendly then (n * large + middle, n * large + (middle - n * small))
          else (n * large + middle, n * large) := by
      intro friendly
      have hfh_s : fh = (fh - 1) + 1 := by omega
      rw [hfh_s, df15Outcome_succ, ← hfh_s, hfilt]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      have hcm := hc_m friendly
      have hcl := hc_l friendly
      have hcs := hc_s_lt friendly
      dsimp only at hcm hcl hcs ⊢
      rw [hcm, hcl]
      set cs := (small + (df15Outcome [small, middle, large] friendly (fh - small)).2,
                 (df15Outcome [small, middle, large] friendly (fh - small)).1)
      have hcs_pos : 0 < cs.1 := by dsimp [cs]; omega
      have hcs_lt : cs.1 < n * large + middle := hcs
      unfold df15Choose
      cases friendly <;> simp [hcs_pos, hcs_lt, show n * large ≤ n * large + (middle - n * small) by omega]
    rw [heval_fh true, heval_fh false]
    simp only [↓reduceIte, Bool.false_eq_true]
    intro heq
    have h2 := congrArg Prod.snd heq
    omega
  refine ⟨⟨?_, ?_⟩, hmain⟩
  · rintro ⟨heap, hne⟩ hdiv
    exact hne (df15Outcome_div_eq small middle large hsmall hsm hlarge hdiv heap)
  · intro hndiv
    set n := middle / small with hn_def
    have hmod_pos : 0 < middle % small := by
      by_contra h0
      have hzero : middle % small = 0 := by omega
      exact hndiv (Nat.dvd_of_mod_eq_zero hzero)
    have hdiv_mod : small * n + middle % small = middle := Nat.div_add_mod middle small
    have hmod_lt : middle % small < small := Nat.mod_lt middle hsmall
    have hn1 : n * small < middle := by nlinarith
    have hn2 : middle < (n + 1) * small := by nlinarith
    exact ⟨(n + 2) * middle + n * large, (hmain n hn1 hn2).1⟩
