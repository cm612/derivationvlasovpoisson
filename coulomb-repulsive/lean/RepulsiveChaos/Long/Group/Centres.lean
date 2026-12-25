module
public import RepulsiveChaos.Long.GroupDefs
public import RepulsiveChaos.Long.Pure.Cubes
public import RepulsiveChaos.Long.Group.Relative

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- (GM5) At most two centres of one passage in one key: three centres of a passage with the same scale and cell have times in an interval of
length `< U/64` (cell length), while all steps of the chain except the last are `≥ U/64` (`min b (t + h/64)`, `h ≥ U`); the middle of three is not last. -/
theorem at_most_two_centres_per_key {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho : ℝ)
    (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (i j : Fin n) (e : ℝ × ℝ)
    (q1 q2 q3 : Fin fam.count) (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (hs1 : samePassage (fam.centre q1) i j e) (hs2 : samePassage (fam.centre q2) i j e)
    (hs3 : samePassage (fam.centre q3) i j e)
    (hk12 : centreKey p a H s (fam.centre q1) = centreKey p a H s (fam.centre q2))
    (hk13 : centreKey p a H s (fam.centre q1) = centreKey p a H s (fam.centre q3)) : False := by
  obtain ⟨-, hV2, hV3⟩ := hfam
  have hk23 : centreKey p a H s (fam.centre q2) = centreKey p a H s (fam.centre q3) :=
    hk12.symm.trans hk13
  -- the chain of this passage
  have hq1 := hV2 q1
  obtain ⟨hlt, hret, hlp, hcl, -⟩ := hq1
  obtain ⟨ha1, hc1, hp1⟩ := id hs1
  have hij : i < j := by rw [← ha1, ← hc1]; exact hlt
  have hret' : retainedExcursion a H s rho i j e := by rw [← ha1, ← hc1, ← hp1]; exact hret
  have hlp' : longPassage p a H s i e := by rw [← ha1, ← hp1]; exact hlp
  have hcl' : cleanLong p a H s i j e := by rw [← ha1, ← hc1, ← hp1]; exact hcl
  obtain ⟨m, -, seq, -, hmem, -, -, hstep⟩ := hV3 i j e hij hret' hlp' hcl'
  -- times strictly increase along the chain
  have hmono : ∀ r r' : Fin m, r.val < r'.val →
      (fam.centre (seq r)).time < (fam.centre (seq r')).time := by
    have key : ∀ d : ℕ, ∀ r r' : Fin m, r'.val = r.val + d + 1 →
        (fam.centre (seq r)).time < (fam.centre (seq r')).time := by
      intro d
      induction d with
      | zero => intro r r' h; exact (hstep r r' (by omega)).1
      | succ d ih =>
        intro r r' h
        have hmid : r'.val - 1 < m := by omega
        exact (ih r ⟨r'.val - 1, hmid⟩ (by simp only; omega)).trans
          (hstep ⟨r'.val - 1, hmid⟩ r' (by simp only; omega)).1
    intro r r' h
    exact key (r'.val - r.val - 1) r r' (by omega)
  -- the times of a passage are at most its end
  have hTle : ∀ q, samePassage (fam.centre q) i j e → (fam.centre q).time ≤ e.2 := by
    intro q hq
    obtain ⟨-, -, -, -, ht⟩ := hV2 q
    obtain ⟨ha, hc, hp⟩ := hq
    have := ht.2
    rw [hp] at this
    exact this
  -- distinct centres of the passage have distinct times
  have hdist : ∀ x y, samePassage (fam.centre x) i j e → samePassage (fam.centre y) i j e →
      x ≠ y → (fam.centre x).time ≠ (fam.centre y).time := by
    intro x y hx hy hne heq
    obtain ⟨rx, hrx⟩ := (hmem x).1 hx
    obtain ⟨ry, hry⟩ := (hmem y).1 hy
    rcases Nat.lt_trichotomy rx.val ry.val with h | h | h
    · have := hmono rx ry h
      rw [hrx, hry] at this
      exact absurd heq (ne_of_lt this)
    · have hrxy : rx = ry := Fin.ext h
      exact hne (by rw [← hrx, ← hry, hrxy])
    · have := hmono ry rx h
      rw [hrx, hry] at this
      exact absurd heq (ne_of_gt this)
  -- two centres of one key: the later one ends the passage
  have hpair : ∀ x y, samePassage (fam.centre x) i j e → samePassage (fam.centre y) i j e →
      centreKey p a H s (fam.centre x) = centreKey p a H s (fam.centre y) →
      (fam.centre x).time < (fam.centre y).time → (fam.centre y).time = e.2 := by
    intro x y hx hy hk hxy
    have hxa : (fam.centre x).anchor = i := hx.1
    have hya : (fam.centre y).anchor = i := hy.1
    obtain ⟨rx, hrx⟩ := (hmem x).1 hx
    obtain ⟨ry, hry⟩ := (hmem y).1 hy
    have hlt' : rx.val < ry.val := by
      rcases Nat.lt_trichotomy rx.val ry.val with h | h | h
      · exact h
      · have hrxy : rx = ry := Fin.ext h
        have hxy' : x = y := by rw [← hrx, ← hry, hrxy]
        subst hxy'
        exact absurd hxy (lt_irrefl _)
      · have := hmono ry rx h
        rw [hry, hrx] at this
        linarith
    have h1lt : rx.val + 1 < m := by omega
    obtain ⟨hlt1, hdef1, -⟩ := hstep rx ⟨rx.val + 1, h1lt⟩ rfl

    rw [hrx] at hlt1 hdef1
    -- the successor of x lies no later than y
    have hle : (fam.centre (seq ⟨rx.val + 1, h1lt⟩)).time ≤ (fam.centre y).time := by
      rcases Nat.lt_or_ge (rx.val + 1) ry.val with h | h
      · have := hmono ⟨rx.val + 1, h1lt⟩ ry h
        rw [hry] at this
        exact this.le
      · have hr : (⟨rx.val + 1, h1lt⟩ : Fin m) = ry := Fin.ext (by show rx.val + 1 = ry.val; omega)
        rw [hr, hry]
    have hyE := hTle y hy
    by_contra hne
    have hlt2 : (fam.centre y).time < e.2 := lt_of_le_of_ne hyE hne
    -- the successor step is the height step, not the end of the passage
    have hT1 : (fam.centre (seq ⟨rx.val + 1, h1lt⟩)).time =
        (fam.centre x).time + tentHeight p a H s (fam.centre x).time i / 64 := by
      rcases min_choice e.2 ((fam.centre x).time + tentHeight p a H s (fam.centre x).time i / 64) with hm | hm
      · rw [hm] at hdef1; linarith
      · rw [hm] at hdef1; exact hdef1
    have hh : 0 < tentHeight p a H s (fam.centre x).time i := by
      have : 0 < tentHeight p a H s (fam.centre x).time i / 64 := by linarith
      linarith
    -- the height is at least its dyadic unit, which fixes the key
    have hkS := congrArg GroupKey.scale hk
    have hkC := congrArg GroupKey.cell hk
    simp only [centreKey] at hkS hkC
    rw [hxa, hya] at hkS hkC
    have hU : heightUnit (heightIndex (tentHeight p a H s (fam.centre x).time i)) ≤
        tentHeight p a H s (fam.centre x).time i := inc_height_ge_unit hh rfl
    have hUpos : 0 < heightUnit (heightIndex (tentHeight p a H s (fam.centre x).time i)) := by
      unfold heightUnit; exact zpow_pos (by norm_num) _
    rw [← hkS] at hkC
    unfold longCellIndex at hkC
    have hL : 0 < cellLength (heightUnit (heightIndex (tentHeight p a H s (fam.centre x).time i))) := by
      unfold cellLength longTheta
      exact div_pos (mul_pos (by norm_num) hUpos) (by norm_num)
    have habs := Int.abs_sub_lt_one_of_floor_eq_floor hkC
    rw [← sub_div, abs_div, abs_of_pos hL, div_lt_one hL] at habs
    have hcell := abs_lt.1 habs
    unfold cellLength longTheta at hcell
    unfold cellLength longTheta at hL
    unfold longTheta at hU hUpos
    have hsx : 0 < (fam.centre y).time - (fam.centre x).time := by linarith
    linarith [hcell.2, hle, hT1, hU, hUpos, hh]
  -- three distinct centres of one passage are impossible
  have hsorted : ∀ x y z : Fin fam.count, samePassage (fam.centre x) i j e →
      samePassage (fam.centre y) i j e → samePassage (fam.centre z) i j e →
      centreKey p a H s (fam.centre x) = centreKey p a H s (fam.centre y) →
      (fam.centre x).time < (fam.centre y).time → (fam.centre y).time < (fam.centre z).time →
      False := by
    intro x y z hx hy hz hk hxy hyz
    have := hpair x y hx hy hk hxy
    have := hTle z hz
    linarith
  have h12' := hdist q1 q2 hs1 hs2 h12
  have h13' := hdist q1 q3 hs1 hs3 h13
  have h23' := hdist q2 q3 hs2 hs3 h23
  rcases lt_or_gt_of_ne h12' with c12 | c12 <;> rcases lt_or_gt_of_ne h13' with c13 | c13 <;>
    rcases lt_or_gt_of_ne h23' with c23 | c23 <;>
    first
    | exact hsorted q1 q2 q3 hs1 hs2 hs3 hk12 c12 c23
    | exact hsorted q1 q3 q2 hs1 hs3 hs2 hk13 c13 (by linarith)
    | exact hsorted q2 q1 q3 hs2 hs1 hs3 (hk12.symm) (by linarith) (by linarith)
    | exact hsorted q2 q3 q1 hs2 hs3 hs1 hk23 (by linarith) (by linarith)
    | exact hsorted q3 q1 q2 hs3 hs1 hs2 (hk13.symm) (by linarith) (by linarith)
    | exact hsorted q3 q2 q1 hs3 hs2 hs1 hk23.symm (by linarith) (by linarith)

/-- Distinct excursions of one function at one level have disjoint interiors: the endpoints of each
lie on the level, while the interior lies strictly below it. -/
theorem excursion_disjoint {r : ℝ → ℝ} {T ρ : ℝ} {e e' : ℝ × ℝ} (hD : DeepExcursion r T ρ e)
    (hD' : DeepExcursion r T ρ e') (hne : e ≠ e') : Disjoint (Ioo e.1 e.2) (Ioo e'.1 e'.2) := by
  obtain ⟨-, hA1, -, hA3, hA4, hA5, -⟩ := hD
  obtain ⟨-, hB1, -, hB3, hB4, hB5, -⟩ := hD'
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hx1', hx2'⟩ := hx'
  rcases lt_trichotomy e.1 e'.1 with h1 | h1 | h1
  · have hmem : e'.1 ∈ Ioo e.1 e.2 := ⟨h1, by linarith⟩
    have := hA5 _ hmem
    linarith
  · rcases lt_trichotomy e.2 e'.2 with h2 | h2 | h2
    · have hmem : e.2 ∈ Ioo e'.1 e'.2 := ⟨by linarith, h2⟩
      have := hB5 _ hmem
      linarith
    · exact hne (Prod.ext h1 h2)
    · have hmem : e'.2 ∈ Ioo e.1 e.2 := ⟨by linarith, h2⟩
      have := hA5 _ hmem
      linarith
  · have hmem : e.1 ∈ Ioo e'.1 e'.2 := ⟨h1, by linarith⟩
    have := hB5 _ hmem
    linarith

/-- (GM6) Same unordered pair, same key: at most two passages (`GM4`; excursions of one pair at one level are interior-disjoint,
`excursions_enumerable`/`DeepExcursion`), so at most `2 × 2 = 4` centres per pair of labels in a group. -/
theorem at_most_four_centres_per_pair {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a)
    (H s rho : ℝ) (hL : StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho)
    (K : GroupKey) (i j : Fin n) (hij : i < j) :
    ((groupCentres p a H s fam K).filter (fun q =>
      (fam.centre q).anchor = i ∧ (fam.centre q).companion = j)).card ≤ 4 := by
  obtain ⟨hsd, -, hspeed, hs, -, -⟩ := hL
  set S := (groupCentres p a H s fam K).filter (fun q =>
    (fam.centre q).anchor = i ∧ (fam.centre q).companion = j) with hS
  have hN2 : (2:ℝ) ≤ p.N := by
    have := hsd.valid.1
    exact_mod_cast this
  have hH : 0 < H := StressChord.speedScale_pos hspeed
  have hposH : ∀ t : ℝ, ∀ i' : Fin n, 0 < tentHeight p a H s t i' := by
    intro t i'
    have hLpos : 0 < logScale p.N := by
      unfold logScale
      apply Real.log_pos
      linarith
    have hkpos : (0:ℝ) < p.k := by
      have : (1:ℝ) ≤ p.k := by exact_mod_cast hsd.valid.2.1
      linarith
    have hlam : 0 < p.lam := hsd.valid.2.2.2.2.2.2.2.1
    have hell : 0 < ell p H := by unfold ell; exact div_pos hlam (pow_pos hH 2)
    have htE : 0 < tentEta p := by unfold tentEta; exact Real.rpow_pos_of_pos hLpos _
    have hsq : 0 < Real.sqrt (tentEta p/(p.k*ell p H)) :=
      Real.sqrt_pos.2 (div_pos htE (mul_pos hkpos hell))
    exact lt_of_lt_of_le hsq ((tent_height_facts p a hsd H s hspeed hs i').2 t).1
  -- membership in the pair's centres of the key
  have hcen : ∀ q ∈ S, centreKey p a H s (fam.centre q) = K ∧ (fam.centre q).anchor = i ∧
      (fam.centre q).companion = j := by
    intro q hq
    obtain ⟨hg, hpair⟩ := Finset.mem_filter.1 hq
    exact ⟨(Finset.mem_filter.1 hg).2, hpair.1, hpair.2⟩
  -- the scale and cell of the key, read off from any of its centres
  have hKinfo : ∀ q, centreKey p a H s (fam.centre q) = K → (fam.centre q).anchor = i →
      K.scale = heightIndex (tentHeight p a H s (fam.centre q).time i) ∧
      K.cell = longCellIndex (heightUnit K.scale) (fam.centre q).time := by
    intro q hq ha
    subst hq
    refine ⟨?_, ?_⟩ <;> simp [centreKey, ha]
  -- the centres of one passage: at most two
  have hfib : ∀ e : ℝ × ℝ, (S.filter (fun q => (fam.centre q).passage = e)).card ≤ 2 := by
    intro e
    by_contra hc
    push_neg at hc
    obtain ⟨c1, c2, c3, h1, h2, h3, n12, n13, n23⟩ := Finset.two_lt_card_iff.1 hc
    obtain ⟨m1, p1⟩ := Finset.mem_filter.1 h1
    obtain ⟨m2, p2⟩ := Finset.mem_filter.1 h2
    obtain ⟨m3, p3⟩ := Finset.mem_filter.1 h3
    obtain ⟨k1, a1, b1⟩ := hcen c1 m1
    obtain ⟨k2, a2, b2⟩ := hcen c2 m2
    obtain ⟨k3, a3, b3⟩ := hcen c3 m3
    exact at_most_two_centres_per_key p a H s rho fam hfam i j e c1 c2 c3 n12 n13 n23
      ⟨a1, b1, p1⟩ ⟨a2, b2, p2⟩ ⟨a3, b3, p3⟩ (k1.trans k2.symm) (k1.trans k3.symm)
  -- the centres of the pair: retained excursion, time in the passage, long passage
  have hcent : ∀ q ∈ S, retainedExcursion a H s rho i j (fam.centre q).passage ∧
      (fam.centre q).time ∈ Icc (fam.centre q).passage.1 (fam.centre q).passage.2 ∧
      longPassage p a H s i (fam.centre q).passage := by
    intro q hq
    obtain ⟨-, ha, hc⟩ := hcen q hq
    obtain ⟨-, hret, hlp, -, ht⟩ := hfam.2.1 q
    rw [ha, hc] at hret
    rw [ha] at hlp
    exact ⟨hret, ht, hlp⟩
  -- at most two passages: three passages would give three intervals meeting one cell
  have hpas : (S.image (fun q => (fam.centre q).passage)).card ≤ 2 := by
    by_contra hc
    push_neg at hc
    obtain ⟨e0, e1, e2, h0, h1, h2, n01, n02, n12⟩ := Finset.two_lt_card_iff.1 hc
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 h0
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨q2, hq2, rfl⟩ := Finset.mem_image.1 h2
    have hUpos : 0 < heightUnit K.scale := by
      unfold heightUnit; exact zpow_pos (by norm_num) _
    have hL0 : 0 < cellLength (heightUnit K.scale) := by
      unfold cellLength longTheta; exact div_pos (mul_pos (by norm_num) hUpos) (by norm_num)
    -- per centre of the key: length, and time inside the cell
    have hone : ∀ q ∈ S, heightUnit K.scale / 200 ≤ (fam.centre q).passage.2 - (fam.centre q).passage.1 ∧
        ((K.cell : ℝ) * cellLength (heightUnit K.scale) ≤ (fam.centre q).time ∧
          (fam.centre q).time ≤ ((K.cell : ℝ) + 1) * cellLength (heightUnit K.scale)) := by
      intro q hq
      obtain ⟨hk, ha, -⟩ := hcen q hq
      obtain ⟨hret', ht, hlp⟩ := hcent q hq
      obtain ⟨hj, hc⟩ := hKinfo q hk ha
      have hUle : heightUnit K.scale ≤ tentHeight p a H s (fam.centre q).time i :=
        inc_height_ge_unit (hposH _ i) hj.symm
      have hlip := (tent_height_facts p a hsd H s hspeed hs i).1
      have hlen := inc_longPassage_len hlip hlp _ ht
      refine ⟨by linarith, ?_, ?_⟩
      · have hfl : ((K.cell : ℤ) : ℝ) ≤ (fam.centre q).time / cellLength (heightUnit K.scale) := by
          rw [hc]; unfold longCellIndex; exact Int.floor_le _
        rw [le_div_iff₀ hL0] at hfl
        exact hfl
      · have hfl : (fam.centre q).time / cellLength (heightUnit K.scale) < ((K.cell : ℤ) : ℝ) + 1 := by
          rw [hc]; unfold longCellIndex; exact Int.lt_floor_add_one _
        rw [div_lt_iff₀ hL0] at hfl
        linarith
    obtain ⟨hl0, hc0⟩ := hone q0 hq0
    obtain ⟨hl1, hc1⟩ := hone q1 hq1
    obtain ⟨hl2, hc2⟩ := hone q2 hq2
    obtain ⟨hr0, ht0, -⟩ := hcent q0 hq0
    obtain ⟨hr1, ht1, -⟩ := hcent q1 hq1
    obtain ⟨hr2, ht2, -⟩ := hcent q2 hq2
    have hℓ : 0 < heightUnit K.scale / 200 := by positivity
    have hcd : ((K.cell : ℝ) + 1) * cellLength (heightUnit K.scale) - (K.cell : ℝ) * cellLength (heightUnit K.scale)
        < heightUnit K.scale / 200 := by
      unfold cellLength longTheta at *
      nlinarith
    exact three_intervals_impossible hℓ hcd
      ![(fam.centre q0).passage, (fam.centre q1).passage, (fam.centre q2).passage]
      (by
        intro r
        fin_cases r
        · exact hl0
        · exact hl1
        · exact hl2)
      (by
        intro r
        fin_cases r
        · exact ⟨(fam.centre q0).time, ⟨ht0.1, ht0.2⟩, hc0.1, hc0.2⟩
        · exact ⟨(fam.centre q1).time, ⟨ht1.1, ht1.2⟩, hc1.1, hc1.2⟩
        · exact ⟨(fam.centre q2).time, ⟨ht2.1, ht2.2⟩, hc2.1, hc2.2⟩)
      (by
        intro r r' hne
        fin_cases r <;> fin_cases r'
        · exact absurd rfl hne
        · exact excursion_disjoint hr0.1 hr1.1 n01
        · exact excursion_disjoint hr0.1 hr2.1 n02
        · exact (excursion_disjoint hr0.1 hr1.1 n01).symm
        · exact absurd rfl hne
        · exact excursion_disjoint hr1.1 hr2.1 n12
        · exact (excursion_disjoint hr0.1 hr2.1 n02).symm
        · exact (excursion_disjoint hr1.1 hr2.1 n12).symm
        · exact absurd rfl hne)
  calc S.card ≤ 2 * (S.image (fun q => (fam.centre q).passage)).card :=
        Finset.card_le_mul_card_image S 2 (fun e _ => hfib e)
    _ ≤ 2 * 2 := Nat.mul_le_mul_left _ hpas
    _ = 4 := by norm_num

/-- (GM9) Assembly, incidence clause: split the centres incident to `i` by the other label (`GM6`), `≤ 4` each, `≤ labels.card - 1` other labels
(a centre with anchor `i` has companion in `labels`; orientation `anchor < companion` makes the two kinds disjoint). -/
theorem group_incidence_assembly {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a)
    (H s rho : ℝ) (hL : StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho) (K : GroupKey) (i : Fin n) (hi : i ∈ groupLabels p a H s fam K) :
    ((groupCentres p a H s fam K).filter (fun q =>
      (fam.centre q).anchor = i ∨ (fam.centre q).companion = i)).card ≤ 4 * (groupLabels p a H s fam K).card := by
  set T := (groupCentres p a H s fam K).filter (fun q =>
    (fam.centre q).anchor = i ∨ (fam.centre q).companion = i) with hT
  set o : Fin fam.count → Fin n := fun q =>
    if (fam.centre q).anchor = i then (fam.centre q).companion else (fam.centre q).anchor with ho
  have hlt : ∀ q, (fam.centre q).anchor < (fam.centre q).companion := fun q => (hfam.2.1 q).1
  have hfib : ∀ i' : Fin n, (T.filter (fun q => o q = i')).card ≤ 4 := by
    intro i'
    rcases lt_trichotomy i i' with h | h | h
    · have hsub : T.filter (fun q => o q = i') ⊆ (groupCentres p a H s fam K).filter
          (fun q => (fam.centre q).anchor = i ∧ (fam.centre q).companion = i') := by
        intro q hq
        obtain ⟨hqT, hoq⟩ := Finset.mem_filter.1 hq
        obtain ⟨hqG, hq'⟩ := Finset.mem_filter.1 hqT
        refine Finset.mem_filter.2 ⟨hqG, ?_⟩
        by_cases hai : (fam.centre q).anchor = i
        · have hoc : o q = (fam.centre q).companion := by simp only [ho, if_pos hai]
          exact ⟨hai, by rw [← hoc]; exact hoq⟩
        · exfalso
          have hci : (fam.centre q).companion = i := hq'.resolve_left hai
          have hao : o q = (fam.centre q).anchor := by simp only [ho, if_neg hai]
          have hai' : (fam.centre q).anchor = i' := by rw [← hao]; exact hoq
          have := hlt q
          rw [hci, hai'] at this
          exact (lt_asymm h this).elim
      exact (Finset.card_le_card hsub).trans (at_most_four_centres_per_pair p a full H s rho hL fam hfam K i i' h)
    · have hempty : T.filter (fun q => o q = i') = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro q hq hoq
        obtain ⟨-, hq'⟩ := Finset.mem_filter.1 hq
        by_cases hai : (fam.centre q).anchor = i
        · have hoc : o q = (fam.centre q).companion := by simp only [ho, if_pos hai]
          have h1 : (fam.centre q).companion = i' := by rw [← hoc]; exact hoq
          have := hlt q
          rw [hai, h1, ← h] at this
          exact lt_irrefl _ this
        · have hci : (fam.centre q).companion = i := hq'.resolve_left hai
          have hao : o q = (fam.centre q).anchor := by simp only [ho, if_neg hai]
          have hai' : (fam.centre q).anchor = i' := by rw [← hao]; exact hoq
          have := hlt q
          rw [hai', hci, ← h] at this
          exact lt_irrefl _ this
      rw [hempty, Finset.card_empty]
      norm_num
    · have hsub : T.filter (fun q => o q = i') ⊆ (groupCentres p a H s fam K).filter
          (fun q => (fam.centre q).anchor = i' ∧ (fam.centre q).companion = i) := by
        intro q hq
        obtain ⟨hqT, hoq⟩ := Finset.mem_filter.1 hq
        obtain ⟨hqG, hq'⟩ := Finset.mem_filter.1 hqT
        refine Finset.mem_filter.2 ⟨hqG, ?_⟩
        by_cases hai : (fam.centre q).anchor = i
        · exfalso
          have hoc : o q = (fam.centre q).companion := by simp only [ho, if_pos hai]
          have h1 : (fam.centre q).companion = i' := by rw [← hoc]; exact hoq
          have := hlt q
          rw [hai, h1] at this
          exact (lt_asymm h this).elim
        · have hci : (fam.centre q).companion = i := hq'.resolve_left hai
          have hao : o q = (fam.centre q).anchor := by simp only [ho, if_neg hai]
          exact ⟨by rw [← hao]; exact hoq, hci⟩
      exact (Finset.card_le_card hsub).trans (at_most_four_centres_per_pair p a full H s rho hL fam hfam K i' i h)
  have himg : T.image o ⊆ groupLabels p a H s fam K := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hqG, -⟩ := Finset.mem_filter.1 hq
    unfold groupLabels
    rw [Finset.mem_biUnion]
    exact ⟨q, hqG, by simp only [ho]; split_ifs <;> simp⟩
  calc T.card ≤ 4 * (T.image o).card := Finset.card_le_mul_card_image T 4 (fun i' _ => hfib i')
    _ ≤ 4 * (groupLabels p a H s fam K).card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-- (GM7) Assembly, diameter clause of `group_midpoint_facts`: `relative_bounds_at_centre` (anchor-companion, `t` within `θU/128` of the cell midpoint `t_*`:
`inc_cell_close`), same-key anchors in one unit cube (`cube_diam`, applied to `x` and `U·V`) and the triangle inequality. -/
theorem group_diameter_assembly (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho : ℝ,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧ rho ∈ Icc (1/2:ℝ) 1 ∧
      negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      let labels := groupLabels p a H s fam K
      labels.Nonempty ∧ ∀ i ∈ labels, ∀ j ∈ labels, scaledR a H t i j + U * ‖scaledW a H t i j‖ ≤ C := by
  obtain ⟨C0, hC0, N0, hrelS⟩ := relative_bounds_at_centre D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨2 * C0 + 4, by positivity, N0, ?_⟩
  intro n p a hfix hN full H s rho hL fam hfam K hK U t labels
  have hU : 0 < U := by
    show 0 < heightUnit K.scale
    unfold heightUnit
    exact zpow_pos (by norm_num) _
  -- the pair distance as a sum of two point distances
  obtain ⟨G, hG⟩ : ∃ G : Fin n → Fin n → ℝ, ∀ x y, G x y =
      scaledR a H t x y + U * ‖scaledW a H t x y‖ := ⟨_, fun _ _ => rfl⟩
  have hgf : ∀ x y, G x y = ‖a.x (t/H) x - a.x (t/H) y‖ +
      ‖U • scaledV a H t x - U • scaledV a H t y‖ := by
    intro x y
    rw [hG]
    simp only [scaledR, relR, relX, scaledW]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hU.le]
  have hself : ∀ x, G x x = 0 := by
    intro x
    rw [hgf]
    simp
  have hsymm : ∀ x y, G x y = G y x := by
    intro x y
    rw [hgf, hgf, norm_sub_rev (a.x (t/H) x), norm_sub_rev (U • scaledV a H t x)]
  have htri : ∀ x y z, G x y ≤ G x z + G z y := by
    intro x y z
    rw [hgf, hgf, hgf]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (a.x (t/H) x) (a.x (t/H) z) (a.x (t/H) y)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (U • scaledV a H t x) (U • scaledV a H t z)
      (U • scaledV a H t y)
    linarith
  -- the centres of the key: anchor cubes and the key's cell
  have hcube : ∀ q, centreKey p a H s (fam.centre q) = K →
      K.xCube = cubeIndex 1 0 (a.x (t/H) (fam.centre q).anchor) ∧
      K.vCube = cubeIndex 1 0 (U • scaledV a H t (fam.centre q).anchor) := by
    intro q hq
    subst hq
    exact ⟨rfl, rfl⟩
  have hpairb : ∀ q ∈ groupCentres p a H s fam K,
      G (fam.centre q).anchor (fam.centre q).companion ≤ C0 := by
    intro q hq
    have hqk : centreKey p a H s (fam.centre q) = K := (Finset.mem_filter.1 hq).2
    obtain ⟨hlt, hret, hlp, hcl, ht⟩ := hfam.2.1 q
    have hj : K.scale = heightIndex (tentHeight p a H s (fam.centre q).time (fam.centre q).anchor) := by
      have := congrArg GroupKey.scale hqk
      simp only [centreKey] at this
      exact this.symm
    have hc : K.cell = longCellIndex (heightUnit K.scale) (fam.centre q).time := by
      have := congrArg GroupKey.cell hqk
      simp only [centreKey] at this
      rw [← hj] at this
      exact this.symm
    have hb := hrelS p a hfix hN full H s rho hL _ _ _ hlt hret hlp hcl (fam.centre q).time ht
    dsimp only at hb
    rw [← hj] at hb
    have hL0 : 0 < cellLength U := by
      unfold cellLength longTheta
      exact div_pos (mul_pos (by norm_num) hU) (by norm_num)
    have hfl1 : (K.cell : ℝ) * cellLength U ≤ (fam.centre q).time := by
      have h1 : (K.cell : ℝ) ≤ (fam.centre q).time / cellLength U := by
        rw [hc]; unfold longCellIndex; exact Int.floor_le _
      rwa [le_div_iff₀ hL0] at h1
    have hfl2 : (fam.centre q).time < ((K.cell : ℝ) + 1) * cellLength U := by
      have h1 : (fam.centre q).time / cellLength U < (K.cell : ℝ) + 1 := by
        rw [hc]; unfold longCellIndex; exact Int.lt_floor_add_one _
      rwa [div_lt_iff₀ hL0] at h1
    have hcl2 : cellLength U / 2 = longTheta * U / 128 := by
      unfold cellLength; ring
    have hwin : t ∈ Icc ((fam.centre q).time - longTheta * U / 128)
        ((fam.centre q).time + longTheta * U / 128) := by
      have hteq : t = ((K.cell : ℝ) + 1/2) * cellLength U := by
        show longCellMid U K.cell = _
        unfold longCellMid; rfl
      rw [← hcl2, hteq]
      constructor <;> nlinarith [hfl1, hfl2]
    rw [hG]
    exact hb t hwin
  -- every anchor of the key lies in one unit cube of the key
  have hanch : ∀ q ∈ groupCentres p a H s fam K, ∀ q' ∈ groupCentres p a H s fam K,
      G (fam.centre q).anchor (fam.centre q').anchor ≤ 4 := by
    intro q hq q' hq'
    have hk := (Finset.mem_filter.1 hq).2
    have hk' := (Finset.mem_filter.1 hq').2
    have hc := hcube q hk
    have hc' := hcube q' hk'
    have hX := cube_diam (x := a.x (t/H) (fam.centre q).anchor) (y := a.x (t/H) (fam.centre q').anchor)
      (hc.1.symm.trans hc'.1)
    have hV := cube_diam (x := U • scaledV a H t (fam.centre q).anchor)
      (y := U • scaledV a H t (fam.centre q').anchor) (hc.2.symm.trans hc'.2)
    rw [hgf]
    have h3 : Real.sqrt 3 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    linarith
  -- labels: each label is a centre's anchor or companion
  have hlabel : ∀ x ∈ labels, ∃ q ∈ groupCentres p a H s fam K,
      (fam.centre q).anchor = x ∨ (fam.centre q).companion = x := by
    intro x hx
    unfold groupLabels at hx
    obtain ⟨q, hq, hx'⟩ := Finset.mem_biUnion.1 hx
    refine ⟨q, hq, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  -- each label is within `C0` of the anchor of some centre of the key
  have hrep : ∀ x ∈ labels, ∃ q ∈ groupCentres p a H s fam K, G x (fam.centre q).anchor ≤ C0 := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := hlabel x hx
    refine ⟨q, hq, ?_⟩
    rcases hxq with h | h
    · rw [← h, hself]; linarith
    · rw [hsymm, ← h]
      exact hpairb q hq
  refine ⟨?_, ?_⟩
  · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hK
    refine ⟨(fam.centre q).anchor, ?_⟩
    show (fam.centre q).anchor ∈ groupLabels p a H s fam K
    exact Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, by simp⟩
  · intro i hi j hj
    obtain ⟨qi, hqi, hbi⟩ := hrep i hi
    obtain ⟨qj, hqj, hbj⟩ := hrep j hj
    rw [← hG]
    have e1 := htri i j (fam.centre qi).anchor
    have e2 := htri (fam.centre qi).anchor j (fam.centre qj).anchor
    have e3 := hanch qi hqi qj hqj
    have e4 : G (fam.centre qj).anchor j ≤ C0 := by
      rw [hsymm]
      exact hbj
    linarith

/-- (GM8) Assembly, overlap clause: a label `i` in a group of `(jScale,cCell)` has its marks `(x_i(t_*), U V_i(t_*))` within `C` of the
group's cubes (`GM7`, `cube_diam`); the marks of `i` depend only on `(jScale,cCell)`, so the cubes are among `≤ (cube_count)²` pairs; a key is
determined by its cubes at fixed scale and cell. -/
theorem group_overlap_assembly (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho : ℝ,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧ rho ∈ Icc (1/2:ℝ) 1 ∧
      negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ jScale cCell (i : Fin n),
      (((groupKeys p a H s fam).filter (fun K =>
        K.scale = jScale ∧ K.cell = cCell ∧ i ∈ groupLabels p a H s fam K)).card : ℝ) ≤ C := by
  obtain ⟨Cd, hCd, N0, hdiam⟩ := group_diameter_assembly D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨(((2 * ⌈Cd⌉₊ + 3) ^ 3 * (2 * ⌈Cd⌉₊ + 3) ^ 3 : ℕ) : ℝ), by positivity, N0, ?_⟩
  intro n p a hfix hN full H s rho hL fam hfam jScale cCell i
  have hdK := hdiam p a hfix hN full H s rho hL fam hfam
  -- marks of the label `i` at the cell midpoint of `(jScale, cCell)`
  set t0 := longCellMid (heightUnit jScale) cCell with ht0
  set S := (groupKeys p a H s fam).filter (fun K =>
    K.scale = jScale ∧ K.cell = cCell ∧ i ∈ groupLabels p a H s fam K) with hS
  obtain ⟨F1, hF1c, hF1⟩ := cube_ball_finset (a.x (t0/H) i) Cd hCd.le
  obtain ⟨F2, hF2c, hF2⟩ := cube_ball_finset ((heightUnit jScale) • scaledV a H t0 i) Cd hCd.le
  -- the cube of a key is the cube of the mark of any of its centres' anchors
  have hcubeK : ∀ (K : GroupKey) (q : Fin fam.count), centreKey p a H s (fam.centre q) = K →
      K.xCube = cubeIndex 1 0 (a.x (longCellMid (heightUnit K.scale) K.cell / H) (fam.centre q).anchor) ∧
      K.vCube = cubeIndex 1 0 ((heightUnit K.scale) •
        scaledV a H (longCellMid (heightUnit K.scale) K.cell) (fam.centre q).anchor) := by
    intro K q hq
    subst hq
    exact ⟨rfl, rfl⟩
  have hkey : ∀ K ∈ S, K.xCube ∈ F1 ∧ K.vCube ∈ F2 := by
    intro K hK
    obtain ⟨hKg, hKs, hKc, hi⟩ := Finset.mem_filter.1 hK
    obtain ⟨q, hqU, hq⟩ := Finset.mem_image.1 hKg
    have hqG : q ∈ groupCentres p a H s fam K := Finset.mem_filter.2 ⟨hqU, hq⟩
    have hcub := hcubeK K q hq
    have ht' : longCellMid (heightUnit K.scale) K.cell = t0 := by rw [hKs, hKc]
    rw [ht'] at hcub
    rw [hKs] at hcub
    have hUp : 0 < heightUnit jScale := by
      unfold heightUnit; exact zpow_pos (by norm_num) _
    have hanc : (fam.centre q).anchor ∈ groupLabels p a H s fam K := by
      unfold groupLabels
      exact Finset.mem_biUnion.2 ⟨q, hqG, by simp⟩
    obtain ⟨-, hpairK⟩ := hdK K hKg
    have hbd := hpairK _ hanc i hi
    rw [ht', hKs] at hbd
    have hR : scaledR a H t0 (fam.centre q).anchor i ≤ Cd := by
      have := mul_nonneg hUp.le (norm_nonneg (scaledW a H t0 (fam.centre q).anchor i))
      linarith
    have hX : ‖a.x (t0/H) (fam.centre q).anchor - a.x (t0/H) i‖ ≤ Cd := by
      have hR' := hR
      unfold scaledR relR relX at hR'
      exact hR'
    have hW : ‖(heightUnit jScale) • scaledV a H t0 (fam.centre q).anchor -
        (heightUnit jScale) • scaledV a H t0 i‖ ≤ Cd := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hUp.le]
      have hWle : (heightUnit jScale) * ‖scaledW a H t0 (fam.centre q).anchor i‖ ≤ Cd := by
        have := norm_nonneg (scaledW a H t0 (fam.centre q).anchor i)
        have hsR := mul_nonneg hUp.le this
        have hR0 : 0 ≤ scaledR a H t0 (fam.centre q).anchor i := by
          unfold scaledR relR; exact norm_nonneg _
        linarith
      unfold scaledW at hWle
      exact hWle
    constructor
    · rw [hcub.1]
      exact hF1 _ ⟨a.x (t0/H) (fam.centre q).anchor, rfl, hX⟩
    · rw [hcub.2]
      exact hF2 _ ⟨_, rfl, hW⟩
  have hinj : Set.InjOn (fun K : GroupKey => (K.xCube, K.vCube)) S := by
    intro K1 hK1 K2 hK2 heq
    obtain ⟨-, hs1, hc1, -⟩ := Finset.mem_filter.1 hK1
    obtain ⟨-, hs2, hc2, -⟩ := Finset.mem_filter.1 hK2
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hx, hv⟩ := heq
    cases K1
    cases K2
    simp only [GroupKey.mk.injEq] at hx hv hs1 hs2 hc1 hc2 ⊢
    subst hx hv
    exact ⟨by rw [hs1, hs2], by rw [hc1, hc2], rfl, rfl⟩
  have hcard : S.card ≤ (F1 ×ˢ F2).card :=
    Finset.card_le_card_of_injOn (fun K : GroupKey => (K.xCube, K.vCube))
      (fun K hK => Finset.mem_product.2 (hkey K hK)) hinj
  rw [Finset.card_product] at hcard
  exact_mod_cast hcard.trans (Nat.mul_le_mul hF1c hF2c)

end RepulsiveChaos
