module

public import RieszChaos.ProofsB.CutM1.PathMeasU
public import RieszChaos.ProofsB.CutM1.CrudeCoord
public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_norm_sub_le_of_coordLip {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Config N → E} {L : ℝ} (hF : CoordLip F L) (Z Z' : Config N) :
    ‖F Z - F Z'‖ ≤ L * ∑ k : Fin N, ‖Z k - Z' k‖ := by
  let P : Finset (Fin N) → Prop := fun S =>
    ∀ Z Z' : Config N, (∀ k ∉ S, Z k = Z' k) →
      ‖F Z - F Z'‖ ≤ L * ∑ k ∈ S, ‖Z k - Z' k‖
  have hP : ∀ S, P S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro Z Z' h
      have hZZ : Z = Z' := funext fun k => h k (by simp)
      subst hZZ
      simp
    | insert a S ha ih =>
      intro Z Z' h
      have h1 : ‖F Z - F (Function.update Z a (Z' a))‖ ≤ L * ‖Z a - Z' a‖ := by
        have hupd := hF Z a (Z a) (Z' a)
        have hZ : Function.update Z a (Z a) = Z := by
          funext k
          by_cases hk : k = a
          · subst hk; simp
          · simp [Function.update_of_ne hk]
        simpa [hZ] using hupd
      have hsum_eq : ∑ k ∈ S, ‖Function.update Z a (Z' a) k - Z' k‖ =
          ∑ k ∈ S, ‖Z k - Z' k‖ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hka : k ≠ a := fun he => ha (he ▸ hk)
        simp [Function.update_of_ne hka]
      have h2 : ‖F (Function.update Z a (Z' a)) - F Z'‖ ≤
          L * ∑ k ∈ S, ‖Z k - Z' k‖ := by
        have h2' := ih (Function.update Z a (Z' a)) Z' ?_
        · rwa [hsum_eq] at h2'
        · intro k hk
          by_cases hka : k = a
          · subst hka
            simp
          · have hk' : k ∉ insert a S := by simp [hk, hka]
            have hZ := h k hk'
            simp [Function.update_of_ne hka, hZ]
      have htri : ‖F Z - F Z'‖ ≤
          ‖F Z - F (Function.update Z a (Z' a))‖ +
            ‖F (Function.update Z a (Z' a)) - F Z'‖ := by
        have heq : F Z - F Z' =
            (F Z - F (Function.update Z a (Z' a))) +
              (F (Function.update Z a (Z' a)) - F Z') := by abel
        rw [heq]
        exact norm_add_le _ _
      have hsum : ∑ k ∈ insert a S, ‖Z k - Z' k‖ =
          ‖Z a - Z' a‖ + ∑ k ∈ S, ‖Z k - Z' k‖ := Finset.sum_insert ha
      calc ‖F Z - F Z'‖
          ≤ L * ‖Z a - Z' a‖ + L * ∑ k ∈ S, ‖Z k - Z' k‖ :=
            htri.trans (add_le_add h1 h2)
        _ = L * (‖Z a - Z' a‖ + ∑ k ∈ S, ‖Z k - Z' k‖) := by ring
        _ = L * ∑ k ∈ insert a S, ‖Z k - Z' k‖ := by rw [hsum]
  have h := hP Finset.univ Z Z' (fun k hk => absurd (Finset.mem_univ k) hk)
  simpa using h

lemma m1_continuous_of_coordLip {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Config N → E} {L : ℝ} (hF : CoordLip F L) (hL0 : 0 ≤ L) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro Z
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (L * (N : ℝ) + 1), by positivity, fun Z' hZ' => ?_⟩
  rw [dist_eq_norm]
  have hsum_le : ∑ k : Fin N, ‖Z' k - Z k‖ ≤ (N : ℝ) * ‖Z' - Z‖ := by
    calc ∑ k : Fin N, ‖Z' k - Z k‖
        ≤ ∑ _k : Fin N, ‖Z' - Z‖ :=
          Finset.sum_le_sum fun k _ => by
            simpa using norm_le_pi_norm (Z' - Z) k
      _ = (N : ℝ) * ‖Z' - Z‖ := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : ‖F Z' - F Z‖ ≤ L * ((N : ℝ) * ‖Z' - Z‖) := by
    calc ‖F Z' - F Z‖ ≤ L * ∑ k : Fin N, ‖Z' k - Z k‖ :=
          m1_norm_sub_le_of_coordLip hF Z' Z
      _ ≤ L * ((N : ℝ) * ‖Z' - Z‖) := mul_le_mul_of_nonneg_left hsum_le hL0
  have hnorm : ‖Z' - Z‖ < ε / (L * (N : ℝ) + 1) := by
    simpa [dist_eq_norm] using hZ'
  have hLN0 : 0 ≤ L * (N : ℝ) := mul_nonneg hL0 (Nat.cast_nonneg N)
  have h4 : L * (N : ℝ) * (ε / (L * (N : ℝ) + 1)) < ε := by
    have hden : 0 < L * (N : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [hLN0, hε]
  have h5 : L * ((N : ℝ) * ‖Z' - Z‖) < ε := by
    by_cases hpos : 0 < L * (N : ℝ)
    · have := mul_lt_mul_of_pos_left hnorm hpos
      nlinarith
    · have hzero : L * (N : ℝ) = 0 := le_antisymm (not_lt.mp hpos) hLN0
      have : L * ((N : ℝ) * ‖Z' - Z‖) = 0 := by
        rw [← mul_assoc, hzero, zero_mul]
      rw [this]
      exact hε
  linarith

lemma m1_coordLip_testedPath_Icc (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T) (i j : Fin N) (start : Fin N) :
    ∃ Tconst : ℝ, 0 ≤ Tconst ∧ ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
      CoordLip (fun Z' : Config N => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z')
        Tconst := by
  obtain ⟨hT, hfield, ⟨CE, hCE0, hCEbound⟩, ⟨M, hM0, hMprof⟩⟩ := profileCore_of_trial D
  let Lq : ℝ := qLipConst D.α D.row D.χ D.hχ N
  have hLqSpec := predictionQ_lipschitz_lval_const (α := D.α) (χ := D.χ) (row := D.row)
    D.hα D.hχ D.hrow hN
  have hLq0 : 0 ≤ Lq := hLqSpec.1
  have hLq : ∀ (lval : ℝ), (lval = signB D.row N ∨ lval = signBPrime D.row N) →
      ∀ p q : Phase,
        ‖(fun p : Phase => predictionQ D.α D.χ D.row N lval p.1 p.2) p -
          (fun p : Phase => predictionQ D.α D.χ D.row N lval p.1 p.2) q‖ ≤ Lq * ‖p - q‖ := by
    simpa [Lq] using hLqSpec.2
  let B : ℝ := bgLip Lq M n
  have hB0 : 0 ≤ B := bgLip_nonneg hLq0 hM0 n
  have hMs : ∀ r ∈ profileTimeInterval D.T, ∀ z z' : Phase,
      dist (D.flow.Φ r s z) (D.flow.Φ r s z') ≤ M * dist z z' :=
    fun r hr z z' => hMprof r hr s (profileTimeInterval_subset hs) z z'
  have hbgAll := m1_coordLip_backgroundPath (α := D.α) (T := D.T) (f := D.g)
    (χ := D.χ) (row := D.row) D.hχ D.hrow hT D.flow.characteristic hN hs n i j
    (Lq := Lq) (M := M) hLq0 hM0 hMs hLq
  have hbg : ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH D.row N),
      CoordLip (fun Z : Config N => backgroundPath D.α D.χ D.row D.flow.Φ n s N i j n k r Z) B :=
    fun k r hr => hbgAll n k r hr
  have hcoordAll := m1_coordLip_testedPath (α := D.α) (T := D.T) (f := D.g)
    (χ := D.χ) (row := D.row) D.hα D.hχ D.hrow hT D.flow.characteristic hN hs n i j
    (Lq := Lq) (M := M) hLq0 hM0 hMs hLq (B := B) hB0 hbg
  refine ⟨bgAdj Lq B M n, bgAdj_nonneg hLq0 hB0 hM0 n, fun u hu => ?_⟩
  exact hcoordAll start n u hu

lemma m1_continuousOn_testedPath_joint_Icc (D : CutTrial) (n : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T)
    (i j : Fin N) (start : Fin N) :
    ContinuousOn (fun q : Config N × ℝ =>
      testedPath D.α D.χ D.row D.flow.Φ n s N i j start n q.2 q.1)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) (signH D.row N)) := by
  obtain ⟨Tconst, hT0, hcoord⟩ := m1_coordLip_testedPath_Icc D n hN hN2 hs i j start
  let H : ℝ := signH D.row N
  have hucZZ : ∀ Z : Config N, Continuous (fun u : ℝ =>
      testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z) :=
    fun Z => (m1_continuous_testedPath_and_rhs D s N i j start n Z).1 n
  rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
  rintro q0 ε hε
  obtain ⟨⟨Z0, u0⟩, hq0⟩ := q0
  have hu0 : u0 ∈ Set.Icc (0 : ℝ) H := hq0.2
  obtain ⟨δu, hδu0, hδu⟩ := Metric.continuous_iff.mp (hucZZ Z0) u0 (ε / 2) (by positivity)
  refine ⟨min δu (ε / (2 * (Tconst * (N : ℝ) + 1))),
    lt_min hδu0 (by positivity), fun q hq => ?_⟩
  obtain ⟨⟨Z, u⟩, hqu⟩ := q
  have hq' : dist (Z, u) (Z0, u0) <
      min δu (ε / (2 * (Tconst * (N : ℝ) + 1))) := by
    simpa [Subtype.dist_eq] using hq
  have hqu' : u ∈ Set.Icc (0 : ℝ) H := hqu.2
  have hZle : dist Z Z0 ≤ dist (Z, u) (Z0, u0) := by
    rw [dist_eq_norm, dist_eq_norm]
    have : (Z, u) - (Z0, u0) = (Z - Z0, u - u0) := rfl
    rw [this, Prod.norm_def]
    exact le_max_left _ _
  have hule : dist u u0 ≤ dist (Z, u) (Z0, u0) := by
    rw [dist_eq_norm, dist_eq_norm]
    have : (Z, u) - (Z0, u0) = (Z - Z0, u - u0) := rfl
    rw [this, Prod.norm_def]
    exact le_max_right _ _
  have hZdist : dist Z Z0 < min δu (ε / (2 * (Tconst * (N : ℝ) + 1))) :=
    lt_of_le_of_lt hZle hq'
  have hudist : dist u u0 < min δu (ε / (2 * (Tconst * (N : ℝ) + 1))) :=
    lt_of_le_of_lt hule hq'
  have h1 : dist (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z)
      (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z0) < ε / 2 := by
    rw [dist_eq_norm]
    have hb := m1_norm_sub_le_of_coordLip (hcoord u hqu') Z Z0
    have hsum_le : ∑ k : Fin N, ‖Z k - Z0 k‖ ≤ (N : ℝ) * ‖Z - Z0‖ := by
      calc ∑ k : Fin N, ‖Z k - Z0 k‖
          ≤ ∑ _k : Fin N, ‖Z - Z0‖ :=
            Finset.sum_le_sum fun k _ => by
              simpa using norm_le_pi_norm (Z - Z0) k
        _ = (N : ℝ) * ‖Z - Z0‖ := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hTN0 : 0 ≤ Tconst * (N : ℝ) := mul_nonneg hT0 (Nat.cast_nonneg N)
    have hZlt : ‖Z - Z0‖ < ε / (2 * (Tconst * (N : ℝ) + 1)) := by
      have := lt_of_lt_of_le hZdist (min_le_right _ _)
      simpa [dist_eq_norm] using this
    have hbound : Tconst * ((N : ℝ) * ‖Z - Z0‖) < ε / 2 := by
      by_cases hpos : 0 < Tconst * (N : ℝ)
      · have hmul := mul_lt_mul_of_pos_left hZlt hpos
        have hden : 0 < 2 * (Tconst * (N : ℝ) + 1) := by positivity
        have hcalc : Tconst * (N : ℝ) * (ε / (2 * (Tconst * (N : ℝ) + 1))) < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num)]
          nlinarith [hTN0, hε]
        nlinarith
      · have hzero : Tconst * (N : ℝ) = 0 := le_antisymm (not_lt.mp hpos) hTN0
        have : Tconst * ((N : ℝ) * ‖Z - Z0‖) = 0 := by
          rw [← mul_assoc, hzero, zero_mul]
        rw [this]
        positivity
    calc ‖testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z -
          testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z0‖
        ≤ Tconst * ∑ k : Fin N, ‖Z k - Z0 k‖ := hb
      _ ≤ Tconst * ((N : ℝ) * ‖Z - Z0‖) := mul_le_mul_of_nonneg_left hsum_le hT0
      _ < ε / 2 := hbound
  have h2 : dist (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z0)
      (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u0 Z0) < ε / 2 := by
    have := hδu u (lt_of_lt_of_le hudist (min_le_left _ _))
    simpa using this
  calc dist (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z)
        (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u0 Z0)
      ≤ dist (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z)
          (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z0) +
        dist (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u Z0)
          (testedPath D.α D.χ D.row D.flow.Φ n s N i j start n u0 Z0) :=
        dist_triangle _ _ _
    _ < ε := by linarith

set_option maxHeartbeats 600000 in
lemma m1_measurable_phaseNewton_indicator (D : CutTrial) (n : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T)
    (i j : Fin N) (start : Fin N) :
    Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        phaseNewtonGenerator D.α N p.1
          (fun Z' => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n p.2 Z')
      else 0) := by
  let H : ℝ := signH D.row N
  let clampH : ℝ → ℝ := fun u => max 0 (min H u)
  have hclamp : Continuous clampH := by dsimp [clampH]; fun_prop
  have hHpos : 0 < H := signH_pos'' D.row hN
  have hclamp_mem : ∀ u, clampH u ∈ Set.Icc (0 : ℝ) H := fun u =>
    ⟨le_max_left _ _, max_le hHpos.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Set.Icc (0 : ℝ) H, clampH u = u := by
    intro u hu
    dsimp [clampH]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hcontJ := m1_continuousOn_testedPath_joint_Icc D n hN hN2 hs i j start
  have hset : MeasurableSet {p : Config N × ℝ | p.2 ∈ Set.Icc (0 : ℝ) H} :=
    (measurableSet_Icc (a := (0 : ℝ)) (b := H)).preimage measurable_snd
  have hterm : ∀ k : Fin N, Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) H then
        fderiv ℝ (fun z : Phase =>
            testedPath D.α D.χ D.row D.flow.Φ n s N i j start n p.2
              (Function.update p.1 k z)) (p.1 k)
          (velocity (p.1 k), newtonAccel D.α N p.1 k)
      else 0) := by
    intro k
    let fk : Config N × ℝ → Phase → Phase := fun p z =>
      testedPath D.α D.χ D.row D.flow.Φ n s N i j start n (clampH p.2)
        (Function.update p.1 k z)
    have hupd : Continuous (fun x : (Config N × ℝ) × Phase =>
        Function.update x.1.1 k x.2) := by
      refine continuous_pi fun l => ?_
      by_cases hl : l = k
      · subst hl
        simpa [Function.update_apply] using
          (continuous_snd : Continuous fun x : (Config N × ℝ) × Phase => x.2)
      · have hcoord : Continuous (fun x : (Config N × ℝ) × Phase => x.1.1 l) := by
          fun_prop
        simpa [Function.update_of_ne hl] using hcoord
    have hmap : Continuous (fun x : (Config N × ℝ) × Phase =>
        (Function.update x.1.1 k x.2, clampH x.1.2)) :=
      hupd.prodMk (hclamp.comp (continuous_snd.comp continuous_fst))
    have hcomp := hcontJ.comp_continuous hmap
      (fun x => ⟨mem_univ _, hclamp_mem x.1.2⟩)
    have hcontfk : Continuous (Function.uncurry fk) := by
      have hfun : Function.uncurry fk = fun x : (Config N × ℝ) × Phase =>
          testedPath D.α D.χ D.row D.flow.Φ n s N i j start n (clampH x.1.2)
            (Function.update x.1.1 k x.2) := by
        funext x
        rfl
      rw [hfun]
      exact hcomp
    have hmeasF := measurable_fderiv_with_param (𝕜 := ℝ) (f := fk) hcontfk
    let q : Config N × ℝ → (Config N × ℝ) × Phase := fun p => (p, p.1 k)
    have hq : Measurable q := measurable_id.prodMk
      ((measurable_pi_apply k).comp measurable_fst)
    let d : Config N × ℝ → Phase := fun p =>
      (velocity (p.1 k), newtonAccel D.α N p.1 k)
    have hd : Measurable d := by
      refine Measurable.prodMk ?_ ?_
      · exact continuous_snd.measurable.comp ((measurable_pi_apply k).comp measurable_fst)
      · exact (RieszChaos.ProofsB.S10.measurable_newtonAccel (α := D.α) N k).comp measurable_fst
    have hpair : Measurable (fun p : Config N × ℝ => (fderiv ℝ (fk p) (p.1 k), d p)) :=
      (hmeasF.comp hq).prod hd
    have hmeasC : Measurable (fun p : Config N × ℝ =>
        fderiv ℝ (fk p) (p.1 k) (d p)) := by
      have heval_cont : Continuous
          (fun q : (Phase →L[ℝ] Phase) × Phase => q.1 q.2) := by
        rw [continuous_iff_continuousAt]
        intro q0
        rw [Metric.continuousAt_iff]
        intro ε hε
        let T0 : Phase →L[ℝ] Phase := q0.1
        let v0 : Phase := q0.2
        have hT0 : 0 ≤ ‖T0‖ := norm_nonneg _
        have hv0 : 0 ≤ ‖v0‖ := norm_nonneg _
        refine ⟨min 1 (min (ε / (2 * (‖v0‖ + 1))) (ε / (2 * (‖T0‖ + 2)))),
          by positivity, fun q hq => ?_⟩
        have hq1 : dist q q0 < 1 := lt_of_lt_of_le hq (min_le_left _ _)
        have hq2 : dist q q0 < min (ε / (2 * (‖v0‖ + 1))) (ε / (2 * (‖T0‖ + 2))) :=
          lt_of_lt_of_le hq (min_le_right _ _)
        have hqL : dist q q0 < ε / (2 * (‖v0‖ + 1)) :=
          lt_of_lt_of_le hq2 (min_le_left _ _)
        have hqR : dist q q0 < ε / (2 * (‖T0‖ + 2)) :=
          lt_of_lt_of_le hq2 (min_le_right _ _)
        have hTle : dist q.1 T0 ≤ dist q q0 := by
          rw [dist_eq_norm, dist_eq_norm]
          have : q - q0 = (q.1 - T0, q.2 - v0) := rfl
          rw [this, Prod.norm_def]
          exact le_max_left _ _
        have hVle : dist q.2 v0 ≤ dist q q0 := by
          rw [dist_eq_norm, dist_eq_norm]
          have : q - q0 = (q.1 - T0, q.2 - v0) := rfl
          rw [this, Prod.norm_def]
          exact le_max_right _ _
        have hδ0 : 0 ≤ dist q q0 := dist_nonneg
        have hmul1 : dist q q0 * (2 * (‖v0‖ + 1)) < ε :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖v0‖ + 1))).mp hqL
        have hmul2 : dist q q0 * (2 * (‖T0‖ + 2)) < ε :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖T0‖ + 2))).mp hqR
        have hTnorm_le : ‖q.1‖ ≤ ‖T0‖ + 1 := by
          have h1 : q.1 = (q.1 - T0) + T0 := by abel
          have hnorm : ‖q.1 - T0‖ ≤ dist q q0 := by
            rw [← dist_eq_norm]
            exact hTle
          calc ‖q.1‖ = ‖(q.1 - T0) + T0‖ := congrArg (fun z : (Phase →L[ℝ] Phase) => ‖z‖) h1
            _ ≤ ‖q.1 - T0‖ + ‖T0‖ := norm_add_le _ _
            _ ≤ dist q q0 + ‖T0‖ := by linarith [hnorm]
            _ ≤ ‖T0‖ + 1 := by linarith [hq1]
        have hterm1 : ‖q.1 - T0‖ * ‖v0‖ < ε / 2 := by
          have h1 : ‖q.1 - T0‖ ≤ dist q q0 := by
            rw [← dist_eq_norm]; exact hTle
          have h2 : ‖q.1 - T0‖ * ‖v0‖ ≤ dist q q0 * (‖v0‖ + 1) := by
            calc ‖q.1 - T0‖ * ‖v0‖ ≤ dist q q0 * ‖v0‖ :=
                  mul_le_mul_of_nonneg_right h1 hv0
              _ ≤ dist q q0 * (‖v0‖ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) hδ0
          nlinarith
        have hterm2 : ‖q.1‖ * ‖q.2 - v0‖ < ε / 2 := by
          have h1 : ‖q.2 - v0‖ ≤ dist q q0 := by
            rw [← dist_eq_norm]; exact hVle
          have h2 : ‖q.1‖ * ‖q.2 - v0‖ ≤ (‖T0‖ + 2) * dist q q0 := by
            calc ‖q.1‖ * ‖q.2 - v0‖ ≤ (‖T0‖ + 1) * dist q q0 :=
                  mul_le_mul hTnorm_le h1 (norm_nonneg _) (by linarith)
              _ ≤ (‖T0‖ + 2) * dist q q0 :=
                  mul_le_mul_of_nonneg_right (by linarith) hδ0
          nlinarith
        calc dist (q.1 q.2) (T0 v0) = ‖q.1 q.2 - T0 v0‖ := dist_eq_norm ..
          _ = ‖(q.1 - T0) v0 + q.1 (q.2 - v0)‖ := by
              congr 1
              have h1 : (q.1 - T0) v0 = q.1 v0 - T0 v0 := rfl
              rw [h1, map_sub]
              abel
          _ ≤ ‖(q.1 - T0) v0‖ + ‖q.1 (q.2 - v0)‖ := norm_add_le _ _
          _ ≤ ‖q.1 - T0‖ * ‖v0‖ + ‖q.1‖ * ‖q.2 - v0‖ := by
              gcongr
              · exact ContinuousLinearMap.le_opNorm _ _
              · exact ContinuousLinearMap.le_opNorm _ _
          _ < ε := by linarith
      have h := heval_cont.measurable.comp hpair
      change Measurable ((fun q : (Phase →L[ℝ] Phase) × Phase => q.1 q.2) ∘
        fun p : Config N × ℝ => (fderiv ℝ (fk p) (p.1 k), d p))
      exact h
    have hEqFun : (fun p : Config N × ℝ =>
        if p.2 ∈ Set.Icc (0 : ℝ) H then
          fderiv ℝ (fun z : Phase =>
              testedPath D.α D.χ D.row D.flow.Φ n s N i j start n p.2
                (Function.update p.1 k z)) (p.1 k)
            (velocity (p.1 k), newtonAccel D.α N p.1 k)
        else 0) =
        fun p : Config N × ℝ =>
          if p.2 ∈ Set.Icc (0 : ℝ) H then
            fderiv ℝ (fk p) (p.1 k) (d p)
          else 0 := by
      funext p
      by_cases hp : p.2 ∈ Set.Icc (0 : ℝ) H
      · simp only [hp, if_true]
        have hfk : fk p = fun z : Phase =>
            testedPath D.α D.χ D.row D.flow.Φ n s N i j start n p.2
              (Function.update p.1 k z) := by
          funext z
          simp [fk, hclamp_eq p.2 hp]
        rw [hfk]
      · simp [hp]
    rw [hEqFun]
    exact Measurable.ite hset hmeasC measurable_const
  have hsum : Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) H then
        phaseNewtonGenerator D.α N p.1
          (fun Z' => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n p.2 Z')
      else 0) := by
    have hsumH : Measurable (fun p : Config N × ℝ =>
        ∑ k : Fin N, if p.2 ∈ Set.Icc (0 : ℝ) H then
          fderiv ℝ (fun z : Phase =>
              testedPath D.α D.χ D.row D.flow.Φ n s N i j start n p.2
                (Function.update p.1 k z)) (p.1 k)
            (velocity (p.1 k), newtonAccel D.α N p.1 k)
        else 0) :=
      Finset.measurable_fun_sum _ fun k _ => hterm k
    have hEq : (fun p : Config N × ℝ =>
        if p.2 ∈ Set.Icc (0 : ℝ) H then
          phaseNewtonGenerator D.α N p.1
            (fun Z' => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n p.2 Z')
        else 0) =
        fun p : Config N × ℝ =>
          ∑ k : Fin N, if p.2 ∈ Set.Icc (0 : ℝ) H then
            fderiv ℝ (fun z : Phase =>
                testedPath D.α D.χ D.row D.flow.Φ n s N i j start n p.2
                  (Function.update p.1 k z)) (p.1 k)
              (velocity (p.1 k), newtonAccel D.α N p.1 k)
          else 0 := by
      funext p
      unfold phaseNewtonGenerator
      by_cases hp : p.2 ∈ Set.Icc (0 : ℝ) H
      · simp only [hp, if_true]
      · simp [hp]
    rw [hEq]
    exact hsumH
  exact hsum

set_option maxHeartbeats 700000 in
lemma m1_measurable_derivWithin_indicator (D : CutTrial) (n : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T)
    (i j : Fin N) (hij : i ≠ j) (start : Fin N) (t : ℕ) :
    Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        derivWithin (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start t p.2 p.1)
          (profileTimeInterval D.T) s
      else 0) := by
  obtain ⟨hT, hfield, ⟨CE, hCE0, hCEbound⟩, ⟨M, hM0, hMprof⟩⟩ := profileCore_of_trial D
  let H : ℝ := signH D.row N
  have hHpos : 0 < H := signH_pos'' D.row hN
  have hHle : H ≤ 1 := signH_le_one'' D.row D.hrow hN
  have hHlt : H < 1 := signH_lt_one_of_two_le D.row D.hrow hN2
  let Step : ℕ → ℝ := fun k => ((1 - H) / 4) * ((1/2 : ℝ) ^ k)
  have hcoef0 : 0 < (1 - H) / 4 := by linarith
  have hSteppos : ∀ k, 0 < Step k := fun k => mul_pos hcoef0 (pow_pos (by norm_num) k)
  have hStep_le : ∀ k, Step k ≤ (1 - H) / 4 := fun k => by
    dsimp [Step]
    have hp : (1/2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hStep_tend : Tendsto Step atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => ((1/2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [Step] using hpow.const_mul ((1 - H) / 4)
  let q : ℕ → Config N × ℝ → Phase := fun k p =>
    ((Step k)⁻¹) • (testedPath D.α D.χ D.row D.flow.Φ n (s + Step k) N i j start t p.2 p.1 -
      testedPath D.α D.χ D.row D.flow.Φ n s N i j start t p.2 p.1)
  have hq_meas : ∀ k, Measurable (q k) := by
    intro k
    have h1 := m1_meas_tested_swap D (s + Step k) n i j start t
    have h2 := m1_meas_tested_swap D s n i j start t
    exact (h1.sub h2).const_smul ((Step k)⁻¹)
  let g : ℕ → Config N × ℝ → Phase := fun k p =>
    if p.2 ∈ Set.Icc (0 : ℝ) H then q k p else 0
  have hset : MeasurableSet {p : Config N × ℝ | p.2 ∈ Set.Icc (0 : ℝ) H} :=
    (measurableSet_Icc (a := (0 : ℝ)) (b := H)).preimage measurable_snd
  have hg_meas : ∀ k, Measurable (g k) := fun k =>
    Measurable.ite hset (hq_meas k) measurable_const
  refine measurable_of_tendsto_metrizable hg_meas ?_
  rw [tendsto_pi_nhds]
  intro p
  by_cases hp : p.2 ∈ Set.Icc (0 : ℝ) H
  · have hu : p.2 ∈ Set.Icc (0 : ℝ) H := hp
    have hpH : p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) := by simpa [H] using hp
    have hts := m1_deriv_bounds_tested_S (α := D.α) (T := D.T) (f := D.g)
      (Φ := D.flow.Φ) D.hT D.flow.characteristic D.hα D.hχ D.hrow hN hN2 n i j p.1
      hCE0 hCEbound hM0 hMprof hfield
    have hsGap : s ∈ m1Gap D.T H := by
      refine ⟨hs.1, ?_⟩
      have hhalf : (1 - H) / 2 ≥ 0 := by linarith
      dsimp [H]
      linarith [hs.2]
    have hder := (hts start t p.2 hu s hsGap).1
    have hsP : s ∈ profileTimeInterval D.T := m1Gap_subset_profile hHpos.le hHle hsGap
    have huniqP : UniqueDiffWithinAt ℝ (profileTimeInterval D.T) s := by
      have hpos : (0 : ℝ) < D.T + 1 := by linarith [D.hT]
      exact (uniqueDiffOn_Icc (a := (0 : ℝ)) (b := D.T + 1) hpos) s
        ⟨hs.1, by linarith [hs.2]⟩
    have hmem : m1Gap D.T H ∈ 𝓝[profileTimeInterval D.T] s :=
      m1Gap_mem_nhdsWithin D.hT hHpos.le hHlt hs
    have hderP := hder.mono_of_mem_nhdsWithin hmem
    have hderiv_eq : derivWithin
        (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start t p.2 p.1)
        (profileTimeInterval D.T) s =
        derivWithin
          (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start t p.2 p.1)
          (m1Gap D.T H) s := by
      rw [hderP.derivWithin huniqP]
    rw [if_pos hpH, hderiv_eq]
    have hgz : (fun k : ℕ => g k p) = fun k => q k p := by
      funext k
      simp only [g]
      rw [if_pos hp]
    rw [hgz]
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hder
    have hy : Tendsto (fun k : ℕ => s + Step k) atTop
        (𝓝[m1Gap D.T H \ {s}] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (fun k : ℕ => s + Step k) ?_ ?_
      · simpa using (tendsto_const_nhds (x := s)).add hStep_tend
      · refine Filter.Eventually.of_forall fun k => ?_
        have hkpos : 0 < Step k := hSteppos k
        have hle : Step k ≤ (1 - H) / 2 := by
          have hhalf : (1 - H) / 4 ≤ (1 - H) / 2 := by linarith
          linarith [hStep_le k, hhalf]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · show 0 ≤ s + Step k
          linarith [hs.1, hkpos]
        · show s + Step k ≤ D.T + (1 - H) / 2
          linarith [hs.2, hle]
        · show s + Step k ≠ s
          intro heq
          linarith [hkpos]
    have hcomp0 := hslope.comp hy
    have hcomp : Tendsto (fun k : ℕ => slope (fun σ =>
        testedPath D.α D.χ D.row D.flow.Φ n σ N i j start t p.2 p.1) s (s + Step k))
        atTop (𝓝 (derivWithin (fun σ =>
          testedPath D.α D.χ D.row D.flow.Φ n σ N i j start t p.2 p.1)
          (m1Gap D.T H) s)) := by
      convert hcomp0 using 2
      · rfl
    have hfun : (fun k : ℕ => slope (fun σ =>
        testedPath D.α D.χ D.row D.flow.Φ n σ N i j start t p.2 p.1) s (s + Step k)) =
        fun k => q k p := by
      funext k
      simp [slope, q, add_sub_cancel_left]
    rw [hfun] at hcomp
    exact hcomp
  · have hpH : p.2 ∉ Set.Icc (0 : ℝ) (signH D.row N) := by simpa [H] using hp
    rw [if_neg hpH]
    have hgz : ∀ k : ℕ, g k p = 0 := fun k => by
      simp only [g]
      rw [if_neg hp]
    simp only [hgz]
    simpa using (tendsto_const_nhds (x := (0 : Phase)))

set_option maxHeartbeats 600000 in
lemma m1_measurable_testedVariationTs_indicator (D : CutTrial) (n : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T)
    (i j : Fin N) (hij : i ≠ j) (start : Fin N) :
    Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j start n p.2 p.1
      else 0) := by
  obtain ⟨hT, hfield, ⟨CE, hCE0, hCEbound⟩, ⟨M, hM0, hMprof⟩⟩ := profileCore_of_trial D
  have hset : MeasurableSet {p : Config N × ℝ | p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N)} :=
    (measurableSet_Icc (a := (0 : ℝ)) (b := signH D.row N)).preimage measurable_snd
  have hgen := m1_measurable_phaseNewton_indicator D n hN hN2 hs i j start
  have hdw := m1_measurable_derivWithin_indicator D n hN hN2 hs i j hij start n
  have hder := m1_measurable_deriv_testedPath_joint D hfield s n i j start n
  have hC : Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        deriv (fun r : ℝ => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n r p.1) p.2
      else 0) := Measurable.ite hset hder measurable_const
  have hEq : (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j start n p.2 p.1
      else 0) =
      fun p : Config N × ℝ =>
        (if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
          phaseNewtonGenerator D.α N p.1
            (fun Z' => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n p.2 Z')
        else 0) +
        (if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
          derivWithin (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n p.2 p.1)
            (profileTimeInterval D.T) s
        else 0) -
        (if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
          deriv (fun r : ℝ => testedPath D.α D.χ D.row D.flow.Φ n s N i j start n r p.1) p.2
        else 0) := by
    funext p
    by_cases hp : p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N)
    · simp only [hp, if_true]
      unfold S10Corrected.testedVariationTs S10Corrected.mathcalTs
      rfl
    · simp [hp]
  rw [hEq]
  exact (hgen.add hdw).sub hC

end RieszChaos.ProofsB.CutM1
