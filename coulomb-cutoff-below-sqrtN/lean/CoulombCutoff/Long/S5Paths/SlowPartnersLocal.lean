module

public import CoulombCutoff.Long.S5Paths.SlowPartnersGlobal

/-!
# rev3 §5.4: very slow partners at a fixed start, ingredients for the local scales (node B.5.9)

Helper file for `slow_partners_local` (`SlowPartners.lean`, rev3 L1748-1771).  At a start
`a ∈ [0, T]` the marks `Z ∼ (g_a dz)^{⊗N}` (`Φ_a = id`) are i.i.d., the possible partners of `i`
are the `j` with `slowPossLoc` and a very slow encounter of `j` is `slowRelLoc (Z j) (Z k)` for some
`k ≠ j`.  As in the global case (`SlowPartnersGlobal`): `eq:pathtube` at `t_0 = a`
(`slow_ball_mass_loc`), the numerology of B.5.12 (`slow_path_exp`), and Lemma `forest` after
conditioning on `z_i` (`slow_iid_count`) give `slow_local_prob`: the count of possible partners
having a very slow encounter exceeds `C_c ℳ` with probability `≤ exp(-c C_c ℳ log N)`.

Differs from the paper: the time interval `[0, L_J]` is arbitrary with `L_J ≤ H`, `a + L_J ≤ T`
(the partner sets are monotone in `L_J`, so the union over `L_J` of `slow_partners_local` is
reduced to `L_J = min(H, T - a)`); the relations are `slowPossLoc`, `slowRelLoc` (the definitions
`slowPoss`, `slowRel` of the global case fix `a = 0`).

Main declarations: `slow_path_exp`, `slowPossLoc`, `slowRelLoc`, `slowLoc_measurable`,
`slow_ball_mass_loc`, `slow_local_data`, `slow_local_prob`, `slow_local_arith`,
`Pcal_le_Mcal_local`, `pLong_le_Pcal`.
-/

@[expose] public section
namespace CoulombCutoff

open MeasureTheory

/-- Exponent facts at a path scale: `η ≤ U`, `η ≤ S`, `H ≤ 1`, `N π ≲ L^{-7}`, `N² b π ≲ L^{-6} ℳ`
for `b = H³ U min(U³,1) η²`, `π = H³ S⁴ η²` (rev3 L1752-1774; B.5.12). -/
theorem slow_path_exp {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    0 < H ∧ H ≤ 1 ∧ 0 < U ∧ etaScale β N ≤ U ∧
      etaScale β N ≤ (rangeOf β).Sslow β N H U ∧ 0 < (rangeOf β).Sslow β N H U ∧
      (N : ℝ) * (H ^ 3 * (rangeOf β).Sslow β N H U ^ 4 * etaScale β N ^ 2) ≤ lScale N ^ (-7 : ℝ) ∧
      (N : ℝ) ^ 2 * (H ^ 3 * (U * min (U ^ 3) 1) * etaScale β N ^ 2) *
          (H ^ 3 * (rangeOf β).Sslow β N H U ^ 4 * etaScale β N ^ 2) ≤
        lScale N ^ (-6 : ℝ) * (rangeOf β).Mcal N H U := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hH0, hU0, h0, h1, z0, z1, -, hrel⟩ := scale_exponents hr hN hs
  have hpos : ∀ x : ℝ, 0 < lScale N ^ x := fun x => Real.rpow_pos_of_pos hL0 x
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  have hUlow : lScale N ^ (-(rangeOf β).eSlow) ≤ U := by
    rcases hs with ⟨-, -, -, ⟨k, hk⟩, -⟩ | ⟨⟨k, hk⟩, -, -, -, -, -, -⟩
    · rw [hk]; exact le_mul_of_one_le_right (hpos _).le (one_le_pow₀ (by norm_num))
    · have hR : lScale N ^ (-(rangeOf β).eSlow) ≤ (rangeOf β).Rsc N := by
        unfold PathRange.Rsc
        refine mono _ _ ?_
        rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange]
      rw [hk]
      exact hR.trans (le_mul_of_one_le_right (hpos _).le (one_le_pow₀ (by norm_num)))
  set h := hExpo N H with hh
  set z := (rangeOf β).zStar N H U with hz
  set u := Real.logb (lScale N) U with hu
  have hUu : U = lScale N ^ u := by rw [hu, Real.rpow_logb hL0 hL.ne' hU0]
  have hHh : H = lScale N ^ (-h) := by
    rw [hh, hExpo, neg_neg, Real.rpow_logb hL0 hL.ne' hH0]
  have hm : h - min u 0 = z + (rangeOf β).zOff := by
    rw [← hrel]
    congr 1
    rcases le_total U 1 with hU1 | hU1
    · rw [min_eq_left hU1, min_eq_left]
      rw [hu, ← Real.logb_one (b := lScale N)]
      exact Real.logb_le_logb_of_le hL hU0 hU1
    · rw [min_eq_right hU1, Real.logb_one, min_eq_right]
      rw [hu, ← Real.logb_one (b := lScale N)]
      exact Real.logb_le_logb_of_le hL one_pos hU1
  have hη : etaScale β N = lScale N ^ (-QExp β) := etaScale_eq β (by omega)
  have hθ : (rangeOf β).theta N H U = (rangeOf β).thetaE h z := PathRange.theta_eq _ _ _ _
  have hS : (rangeOf β).Sslow β N H U = lScale N ^ (-QExp β + (rangeOf β).thetaE h z + deltaPath) := by
    unfold PathRange.Sslow
    rw [hη, hθ, ← Real.rpow_add hL0]; congr 1; ring
  have hUmin : U * min (U ^ 3) 1 = lScale N ^ (u + 3 * min u 0) := by
    rcases le_total U 1 with hU1 | hU1
    · have hu0 : u ≤ 0 := by
        rw [hu, ← Real.logb_one (b := lScale N)]
        exact Real.logb_le_logb_of_le hL hU0 hU1
      rw [min_eq_left (pow_le_one₀ hU0.le hU1), min_eq_left hu0, hUu, ← Real.rpow_natCast,
        ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
      congr 1; push_cast; ring
    · have hu0 : 0 ≤ u := by
        rw [hu, ← Real.logb_one (b := lScale N)]
        exact Real.logb_le_logb_of_le hL one_pos hU1
      rw [min_eq_right (one_le_pow₀ hU1), min_eq_right hu0, mul_one, mul_zero, add_zero, hUu]
  have hmax : max U 1 = lScale N ^ (max u 0) := by
    rcases le_total U 1 with hU1 | hU1
    · have hu0 : u ≤ 0 := by
        rw [hu, ← Real.logb_one (b := lScale N)]
        exact Real.logb_le_logb_of_le hL hU0 hU1
      rw [max_eq_right hU1, max_eq_right hu0]; simp
    · have hu0 : 0 ≤ u := by
        rw [hu, ← Real.logb_one (b := lScale N)]
        exact Real.logb_le_logb_of_le hL one_pos hU1
      rw [max_eq_left hU1, max_eq_left hu0, hUu]
  have hM : (rangeOf β).Mcal N H U = lScale N ^ ((rangeOf β).eP - z + max u 0) := by
    unfold PathRange.Mcal PathRange.Pcal
    rw [hmax, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1
  have key : 42 - 3 * h - 2 * QExp β + 4 * (-QExp β + (rangeOf β).thetaE h z + deltaPath) ≤ -7 ∧
      84 + (-3 * h + u + 3 * min u 0 - 2 * QExp β) +
        (-3 * h - 2 * QExp β + 4 * (-QExp β + (rangeOf β).thetaE h z + deltaPath)) -
        ((rangeOf β).eP - z + max u 0) ≤ -6 ∧
      (rangeOf β).eSlow ≤ QExp β ∧ 0 ≤ (rangeOf β).thetaE h z + deltaPath := by
    rcases hr with hr | hr
    · have hβ' : β ≤ 67 / 120 := by
        by_contra hb
        have he : rangeOf β = extRange := by simp [rangeOf, hb]
        rw [hr] at he
        exact absurd (congrArg PathRange.eP he) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_std hβ.1 hβ'
      rw [hr] at z1 h1 hm ⊢
      have z1' : z ≤ 0.47 := by norm_num [stdRange] at z1; linarith
      have h1' : h ≤ 4.26 := by norm_num [stdRange] at h1; linarith
      have hs' : StdExp (QExp β) h z := ⟨q0, q1, h0, h1', z0, z1'⟩
      have e1 := slow_Npi_std hs'
      have e2 := slow_pair_std hs' hm
      simp only [PathRange.thetaE, stdRange, deltaPath] at e1 e2 ⊢
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hβ' : 67 / 120 < β := by
        by_contra hb
        have he : rangeOf β = stdRange := by simp [rangeOf, not_lt.mp hb]
        rw [hr] at he
        exact absurd (congrArg PathRange.eP he) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_ext hβ' hβ.2
      rw [hr] at z1 h1 hm ⊢
      have z1' : z ≤ 0.75 := by norm_num [extRange] at z1; linarith
      have h1' : h ≤ 4.02 := by norm_num [extRange] at h1; linarith
      have hs' : ExtExp (QExp β) h z := ⟨q0, q1, h0, h1', z0, z1'⟩
      have e1 := slow_Npi_ext hs'
      have e2 := slow_pair_ext hs' hm
      simp only [PathRange.thetaE, extRange, deltaPath] at e1 e2 ⊢
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hp : ∀ (a : ℝ) (n : ℕ), (lScale N ^ a) ^ n = lScale N ^ (a * n) := fun a n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul hN0.le]; norm_num
  set s : ℝ := -QExp β + (rangeOf β).thetaE h z + deltaPath with hs_def
  refine ⟨hH0, ?_, hU0, ?_, ?_, by rw [hS]; exact hpos _, ?_, ?_⟩
  · rw [hHh]; exact Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith)
  · rw [hη]; exact (mono _ _ (by linarith)).trans hUlow
  · rw [hS, hη]; exact mono _ _ (by linarith)
  · calc (N : ℝ) * (H ^ 3 * (rangeOf β).Sslow β N H U ^ 4 * etaScale β N ^ 2)
        = lScale N ^ (42 + ((-h) * (3 : ℕ) + s * (4 : ℕ) + (-QExp β) * (2 : ℕ))) := by
          rw [hS, hη, hHh, hNL]
          simp only [hp, ← Real.rpow_add hL0]
      _ ≤ lScale N ^ (-7 : ℝ) := mono _ _ (by push_cast; linarith)
  · calc (N : ℝ) ^ 2 * (H ^ 3 * (U * min (U ^ 3) 1) * etaScale β N ^ 2) *
          (H ^ 3 * (rangeOf β).Sslow β N H U ^ 4 * etaScale β N ^ 2)
        = lScale N ^ (84 + (((-h) * (3 : ℕ) + (u + 3 * min u 0) + (-QExp β) * (2 : ℕ)) +
            ((-h) * (3 : ℕ) + s * (4 : ℕ) + (-QExp β) * (2 : ℕ)))) := by
          rw [hS, hη, hHh, hUmin, hNL]
          simp only [hp, ← Real.rpow_add hL0]
          congr 1; push_cast; ring
      _ ≤ lScale N ^ (-6 : ℝ) * (rangeOf β).Mcal N H U := by
          rw [hM, ← Real.rpow_add hL0]
          exact mono _ _ (by push_cast; linarith)


/-- The possible-partner relation at a general start `a` (rev3 L1708-1712, `eq:possible`, with
`Φ_a Z = Z`): `slowPoss` with `refPos φ a`. -/
def slowPossLoc (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc U H a LJ : ℝ) (z z' : Phase) :
    Prop :=
  U / Cc ≤ phaseDist z z' ∧ phaseDist z z' ≤ Cc * U ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * H * etaScale β N

/-- The very-slow-encounter relation at a general start `a` (rev3 L1752-1771). -/
def slowRelLoc (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc S H a LJ : ℝ) (z z' : Phase) :
    Prop :=
  phaseDist z z' ≤ Cc * S ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * H * etaScale β N

/-- `slowRelLoc` is symmetric. -/
theorem slowRelLoc_symm (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc S H a LJ : ℝ)
    (z z' : Phase) : slowRelLoc φ β N Cc S H a LJ z z' ↔ slowRelLoc φ β N Cc S H a LJ z' z := by
  have h1 : ∀ x y : Phase, phaseDist x y = phaseDist y x := fun x y => by
    unfold phaseDist; rw [norm_sub_rev x.1, norm_sub_rev x.2]
  have h2 : ∀ (s : ℝ) (x y : Phase), ‖refPos φ a s x - refPos φ a s y‖ =
      ‖refPos φ a s y - refPos φ a s x‖ := fun s x y => norm_sub_rev _ _
  unfold slowRelLoc
  rw [h1 z z']
  simp only [h2 _ z z']

/-- The set of `(z, z')` with `min_{s ∈ [0, LJ]} |x_s(z) - x_s(z')| ≤ c` (start `a`) is closed. -/
theorem isClosed_exists_refPos_le_loc {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (a LJ c : ℝ) :
    IsClosed {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
      ‖refPos φ a s q.1 - refPos φ a s q.2‖ ≤ c} := by
  have hc := IsVlasovCharacteristic.continuous hω hf hφ
  have hcont : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
      ‖refPos φ a p.1 p.2.1 - refPos φ a p.1 p.2.2‖) := by
    unfold refPos
    have h1 : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        φ (a + (p.1 : ℝ)) a p.2.1) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        (a + (p.1 : ℝ), a, p.2.1))
    have h2 : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        φ (a + (p.1 : ℝ)) a p.2.2) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        (a + (p.1 : ℝ), a, p.2.2))
    exact ((continuous_fst.comp h1).sub (continuous_fst.comp h2)).norm
  have hcl : IsClosed {p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) |
      ‖refPos φ a p.1 p.2.1 - refPos φ a p.1 p.2.2‖ ≤ c} :=
    isClosed_le hcont continuous_const
  have := (isClosedMap_snd_of_compactSpace (X := Set.Icc (0 : ℝ) LJ) (Y := Phase × Phase)) _ hcl
  convert this using 1
  ext q
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨(⟨s, hs⟩, q), h, rfl⟩
  · rintro ⟨⟨⟨s, hs⟩, q'⟩, h, rfl⟩
    exact ⟨s, hs, h⟩

/-- Measurability of the two relations at a general start. -/
theorem slowLoc_measurable {ω T β c C₀ : ℝ} {fin : Phase → ℝ}
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (hω : ω = 1 ∨ ω = -1) (Cc U S H a LJ : ℝ) :
    MeasurableSet {q : Phase × Phase | slowPossLoc φ β N Cc U H a LJ q.1 q.2} ∧
      MeasurableSet {q : Phase × Phase | slowRelLoc φ β N Cc S H a LJ q.1 q.2} := by
  have hex := isClosed_exists_refPos_le_loc hω hS.sol hS.char a LJ (Cc * H * etaScale β N)
  have hd : Continuous (fun q : Phase × Phase => phaseDist q.1 q.2) := by
    unfold phaseDist; fun_prop
  constructor
  · have : {q : Phase × Phase | slowPossLoc φ β N Cc U H a LJ q.1 q.2} =
        {q | U / Cc ≤ phaseDist q.1 q.2} ∩ ({q | phaseDist q.1 q.2 ≤ Cc * U} ∩
          {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ a s q.1 - refPos φ a s q.2‖ ≤ Cc * H * etaScale β N}) := by
      ext q; simp only [slowPossLoc, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [this]
    exact ((isClosed_le continuous_const hd).measurableSet).inter
      (((isClosed_le hd continuous_const).measurableSet).inter hex.measurableSet)
  · have : {q : Phase × Phase | slowRelLoc φ β N Cc S H a LJ q.1 q.2} =
        {q | phaseDist q.1 q.2 ≤ Cc * S} ∩
          {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ a s q.1 - refPos φ a s q.2‖ ≤ Cc * H * etaScale β N} := by
      ext q; simp only [slowRelLoc, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [this]
    exact ((isClosed_le hd continuous_const).measurableSet).inter hex.measurableSet

/-- The reference law `g_a dz` at a start `a ∈ [0, T]` is a probability measure. -/
theorem vlasovMeasure_ref_isProb {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) T) :
    IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) := by
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hP.ω_mem hP.T_pos hP.datum hP.mollifier
    hP.moll_const
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  obtain ⟨-, hpos, hint1, -⟩ := hbt a ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hI : Integrable (referenceDensity ϕ Cg W fin φ N a) :=
    Integrable.of_integral_ne_zero (by rw [hint1]; norm_num)
  refine ⟨?_⟩
  unfold vlasovMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun z => (hpos z).le),
    hint1]
  simp

/-- `ℳ ≥ L⁴` at a path scale (`z_* ≤ eSlow - zOff`, `eP - z_* ≥ 4`, `max(U,1) ≥ 1`). -/
theorem Mcal_ge_four {β : ℝ} {N : ℕ} (hN : 2 ≤ N) {T Δ U H a LJ : ℝ}
    (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    lScale N ^ (4 : ℝ) ≤ (rangeOf β).Mcal N H U := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  have hL : 1 < lScale N := one_lt_lScale hN
  obtain ⟨-, -, -, -, -, hz, -, -⟩ := scale_exponents hr hN hs
  have hP : (4 : ℝ) ≤ (rangeOf β).eP - (rangeOf β).zStar N H U := by
    rcases hr with h | h <;> rw [h] at hz ⊢ <;> norm_num [stdRange, extRange] at hz ⊢ <;> linarith
  unfold PathRange.Mcal PathRange.Pcal
  rw [← Real.rpow_add (by linarith)]
  rw [show (rangeOf β).eP + -(rangeOf β).zStar N H U = (rangeOf β).eP - (rangeOf β).zStar N H U
    by ring]
  calc lScale N ^ (4 : ℝ) ≤ lScale N ^ ((rangeOf β).eP - (rangeOf β).zStar N H U) :=
        Real.rpow_le_rpow_of_exponent_le hL.le hP
    _ = lScale N ^ ((rangeOf β).eP - (rangeOf β).zStar N H U) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)


/-- The `g_a dz`-mass of the phase ball of radius `C_c W₀` around `z` in which the reference path
(from the start `a`) comes within `C_c H η` of that of `z` during `[0, L_J]` is
`≤ K H³ (W₀ min(W₀³, 1)) η²` (`eq:pathtube`, `e = 0`, `l = C_c H η`, `C_p = C_c`; `W₀ ≥ η`). -/
theorem slow_ball_mass_loc {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cc : ℝ} (hCc : 1 ≤ Cc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → ∀ a ∈ Set.Icc (0 : ℝ) T, ∀ H LJ W₀ : ℝ, 0 < H → H ≤ 1 →
        0 ≤ LJ → LJ ≤ H → a + LJ ≤ T → etaScale β N ≤ W₀ → ∀ z : Phase,
        vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a
            {z' | phaseDist z z' ≤ Cc * W₀ ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
              ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * H * etaScale β N} ≤
          ENNReal.ofReal (K * (H ^ 3 * (W₀ * min (W₀ ^ 3) 1) * etaScale β N ^ 2)) := by
  obtain ⟨C, hC⟩ := pathtube_bound ω T β c C₀ κ χ W n fin ϕ Cg hP Cc hCc
  refine ⟨max C 0 * Cc ^ 2, by positivity, fun f φ N Kε hsol a ha H LJ W₀ hH hH1 hLJ0 hLJH hLJT
    hW₀ z => ?_⟩
  have hN0' : (0 : ℝ) < N := by have := hsol.two_le; exact_mod_cast (by omega : 0 < N)
  have hη0 : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    exact Real.rpow_pos_of_pos (by positivity) _
  have hW0 : 0 < W₀ := lt_of_lt_of_le hη0 hW₀
  have hCc0 : 0 < Cc := by linarith
  have hmeas := hC f φ N Kε hsol a ha H LJ W₀ (Cc * H * etaScale β N) hH hH1 hLJ0
    (hLJH.trans (by nlinarith)) hLJT hW₀ (by positivity)
    (by
      calc Cc * H * etaScale β N ≤ Cc * H * W₀ := by gcongr
        _ = Cc * H * W₀ := rfl) z (fun _ => 0) rfl (fun s s' => by simp; positivity)
  have hsub : {z' | phaseDist z z' ≤ Cc * W₀ ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
        ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * H * etaScale β N} ⊆
      {z' | phaseDist z z' ≤ Cc * W₀ ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
        ‖refPos φ a s z + (fun _ => (0 : Pos)) s - refPos φ a s z'‖ ≤ Cc * H * etaScale β N} := by
    rintro z' ⟨h1, s, hs, h⟩
    refine ⟨h1, s, hs, ?_⟩
    simpa using h
  refine (measure_mono hsub).trans (hmeas.trans (ENNReal.ofReal_le_ofReal ?_))
  have hC0 : C ≤ max C 0 := le_max_left _ _
  have hq : 0 ≤ H * W₀ * min (W₀ ^ 3) 1 * (Cc * H * etaScale β N) ^ 2 := by
    have : 0 ≤ min (W₀ ^ 3) 1 := le_min (by positivity) zero_le_one
    positivity
  calc C * H * W₀ * min (W₀ ^ 3) 1 * (Cc * H * etaScale β N) ^ 2
      = C * (H * W₀ * min (W₀ ^ 3) 1 * (Cc * H * etaScale β N) ^ 2) := by ring
    _ ≤ max C 0 * (H * W₀ * min (W₀ ^ 3) 1 * (Cc * H * etaScale β N) ^ 2) :=
        mul_le_mul_of_nonneg_right hC0 hq
    _ = _ := by ring

/-- **The masses `b, π` and the numerology at a path scale and a start `a`** (rev3 L1752-1774;
B.5.9, B.5.12): the `g_a dz`-masses of `slowPossLoc`, `slowRelLoc` are `≤ b`, `≤ π`, with
`N π ≤ N^{-c₁}` and `N² b π ≤ N^{-c₂} C_c ℳ`. -/
theorem slow_local_data {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cc : ℝ} (hCc : 1 ≤ Cc) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₁ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N → ∀ Δ U H a LJ₀ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ₀ → a ∈ Set.Icc (0 : ℝ) T → ∀ LJ : ℝ, 0 ≤ LJ →
      LJ ≤ H → a + LJ ≤ T →
        ∃ b π : ℝ, 0 ≤ b ∧ 0 ≤ π ∧
          (∀ z, vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a
            {z' | slowPossLoc φ β N Cc U H a LJ z z'} ≤ ENNReal.ofReal b) ∧
          (∀ z, vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a
            {z' | slowRelLoc φ β N Cc ((rangeOf β).Sslow β N H U) H a LJ z z'} ≤
              ENNReal.ofReal π) ∧
          (N : ℝ) * π ≤ (N : ℝ) ^ (-c₁) ∧
          (N : ℝ) ^ 2 * b * π ≤ (N : ℝ) ^ (-c₂) * (Cc * (rangeOf β).Mcal N H U) := by
  obtain ⟨K, hK0, hK⟩ := slow_ball_mass_loc hP hCc
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → K ^ 2 + K + 1 ≤ lScale N ^ (3 : ℝ) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (3 / 42 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (K ^ 2 + K + 1)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 h2
    refine ⟨N₁, fun N hN => ?_⟩
    have := hN₁ N hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e : lScale N ^ (3 : ℝ) = (N : ℝ) ^ (3 / 42 : ℝ) := by
      unfold lScale; rw [← Real.rpow_mul hN0]; norm_num
    rw [e]; exact this
  refine ⟨1 / 12, 1 / 14, by norm_num, by norm_num, N₁, ?_⟩
  intro f φ N Kε hS hN Δ U H a LJ₀ hs ha LJ hLJ0 hLJH hLJT
  have hN2 := hS.two_le
  obtain ⟨hH0, hH1, hU0, hηU, hηS, hS0, hNπ, hpair⟩ := slow_path_exp hP.β_mem hN2 hs
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hKL := hN₁ N hN
  have hpos : ∀ x : ℝ, 0 < lScale N ^ x := fun x => Real.rpow_pos_of_pos hL0 x
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  have hNc : ∀ a : ℝ, (N : ℝ) ^ a = lScale N ^ (42 * a) := fun a => by
    unfold lScale; rw [← Real.rpow_mul hN0.le]; congr 1; ring
  have hη0' : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    exact Real.rpow_pos_of_pos (by positivity) _
  set η := etaScale β N with hη
  set S := (rangeOf β).Sslow β N H U with hSdef
  have hη0 : 0 < η := hη0'
  have hMpos : 0 ≤ (rangeOf β).Mcal N H U := by
    unfold PathRange.Mcal PathRange.Pcal
    have : 0 < lScale N ^ (rangeOf β).eP := hpos _
    positivity
  have hK3 : K ≤ lScale N ^ (3 : ℝ) := by nlinarith [sq_nonneg K]
  have hK23 : K ^ 2 ≤ lScale N ^ (3 : ℝ) := by nlinarith
  refine ⟨K * (H ^ 3 * (U * min (U ^ 3) 1) * η ^ 2), K * (H ^ 3 * S ^ 4 * η ^ 2),
    by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · intro z
    have hsub : {z' | slowPossLoc φ β N Cc U H a LJ z z'} ⊆ {z' | phaseDist z z' ≤ Cc * U ∧
        ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * H * η} :=
      fun z' hz' => ⟨hz'.2.1, hz'.2.2⟩
    exact (measure_mono hsub).trans (hK f φ N Kε hS a ha H LJ U hH0 hH1 hLJ0 hLJH hLJT hηU z)
  · intro z
    have hsub : {z' | slowRelLoc φ β N Cc S H a LJ z z'} ⊆ {z' | phaseDist z z' ≤ Cc * S ∧
        ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * H * η} :=
      fun z' hz' => ⟨hz'.1, hz'.2⟩
    refine (measure_mono hsub).trans ((hK f φ N Kε hS a ha H LJ S hH0 hH1 hLJ0 hLJH hLJT hηS z).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have hmin : S * min (S ^ 3) 1 ≤ S ^ 4 := by
      calc S * min (S ^ 3) 1 ≤ S * S ^ 3 := mul_le_mul_of_nonneg_left (min_le_left _ _) hS0.le
        _ = S ^ 4 := by ring
    have : 0 ≤ K * (H ^ 3 * η ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmin this]
  · have e : (N : ℝ) ^ (-(1 / 12 : ℝ)) = lScale N ^ (-(7 / 2 : ℝ)) := by
      rw [hNc]; congr 1; norm_num
    rw [e]
    calc (N : ℝ) * (K * (H ^ 3 * S ^ 4 * η ^ 2)) = K * ((N : ℝ) * (H ^ 3 * S ^ 4 * η ^ 2)) := by
          ring
      _ ≤ lScale N ^ (3 : ℝ) * lScale N ^ (-7 : ℝ) :=
          mul_le_mul hK3 hNπ (by positivity) (hpos _).le
      _ = lScale N ^ (-4 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
      _ ≤ _ := mono _ _ (by norm_num)
  · have e : (N : ℝ) ^ (-(1 / 14 : ℝ)) = lScale N ^ (-(3 : ℝ)) := by
      rw [hNc]; congr 1; norm_num
    rw [e]
    have h1 : (N : ℝ) ^ 2 * (K * (H ^ 3 * (U * min (U ^ 3) 1) * η ^ 2)) *
        (K * (H ^ 3 * S ^ 4 * η ^ 2)) =
        K ^ 2 * ((N : ℝ) ^ 2 * (H ^ 3 * (U * min (U ^ 3) 1) * η ^ 2) *
          (H ^ 3 * S ^ 4 * η ^ 2)) := by ring
    rw [h1]
    calc K ^ 2 * ((N : ℝ) ^ 2 * (H ^ 3 * (U * min (U ^ 3) 1) * η ^ 2) *
          (H ^ 3 * S ^ 4 * η ^ 2))
        ≤ K ^ 2 * (lScale N ^ (-6 : ℝ) * (rangeOf β).Mcal N H U) :=
          mul_le_mul_of_nonneg_left hpair (by positivity)
      _ ≤ lScale N ^ (3 : ℝ) * (lScale N ^ (-6 : ℝ) * (rangeOf β).Mcal N H U) :=
          mul_le_mul_of_nonneg_right hK23 (mul_nonneg (hpos _).le hMpos)
      _ = lScale N ^ (-(3 : ℝ)) * (rangeOf β).Mcal N H U := by
          rw [← mul_assoc, ← Real.rpow_add hL0]; norm_num
      _ ≤ lScale N ^ (-(3 : ℝ)) * (Cc * (rangeOf β).Mcal N H U) := by
          refine mul_le_mul_of_nonneg_left ?_ (hpos _).le
          nlinarith


open Classical in
/-- **Very slow partners of a fixed label at a fixed start, product law** (rev3 L1752-1771; B.5.9):
for the marks `Z ∼ (g_a dz)^{⊗N}` the number of possible partners of `i` with a very slow
encounter exceeds `C_c ℳ` with probability `≤ exp(-c C_c ℳ log N)`. -/
theorem slow_local_prob {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cc : ℝ} (hCc : 1 ≤ Cc) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₂ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₂ ≤ N → ∀ Δ U H a LJ₀ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ₀ → a ∈ Set.Icc (0 : ℝ) T → ∀ LJ : ℝ, 0 ≤ LJ →
      LJ ≤ H → a + LJ ≤ T → ∀ i : Fin N,
        Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
          {Z | Cc * (rangeOf β).Mcal N H U <
            ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
              slowPossLoc φ β N Cc U H a LJ (Z i) (Z j) ∧ ∃ k, k ≠ j ∧
                slowRelLoc φ β N Cc ((rangeOf β).Sslow β N H U) H a LJ (Z j) (Z k))).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(c' * (Cc * (rangeOf β).Mcal N H U) * Real.log N))) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, N₁, hdata⟩ := slow_local_data hP hCc
  obtain ⟨c', hc', N₀, hA⟩ := slow_iid_count hc₁ hc₂
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, ∀ N : ℕ, N₃ ≤ N → 2 ≤ lScale N ^ (4 : ℝ) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (4 / 42 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.1 h2
    refine ⟨N₃, fun N hN => ?_⟩
    have := hN₃ N hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e : lScale N ^ (4 : ℝ) = (N : ℝ) ^ (4 / 42 : ℝ) := by
      unfold lScale; rw [← Real.rpow_mul hN0]; norm_num
    rw [e]; exact this
  refine ⟨c', hc', max (max N₀ N₁) N₃, ?_⟩
  intro f φ N Kε hS hN Δ U H a LJ₀ hs ha LJ hLJ0 hLJH hLJT i
  have hN₀ : N₀ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  have hN₁ : N₁ ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hN
  have hN₃' : N₃ ≤ N := (le_max_right _ _).trans hN
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hprob := vlasovMeasure_ref_isProb hP hS ha
  obtain ⟨b, π, hb0, hπ0, hbm, hπm, h1, h2⟩ := hdata f φ N Kε hS hN₁ Δ U H a LJ₀ hs ha LJ hLJ0
    hLJH hLJT
  have hM := Mcal_ge_four (β := β) hS.two_le hs
  have hL0 : 0 ≤ lScale N ^ (4 : ℝ) :=
    Real.rpow_nonneg (one_pos.le.trans (one_lt_lScale hS.two_le).le) _
  have hu2 : 2 ≤ Cc * (rangeOf β).Mcal N H U := by
    have := hN₃ N hN₃'
    nlinarith
  obtain ⟨hmP, hmR⟩ := slowLoc_measurable hS hω Cc U ((rangeOf β).Sslow β N H U) H a LJ
  exact hA N hN₀ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
    (slowPossLoc φ β N Cc U H a LJ) (slowRelLoc φ β N Cc ((rangeOf β).Sslow β N H U) H a LJ)
    hmP hmR (slowRelLoc_symm φ β N Cc _ H a LJ) b π _ hb0 hπ0 hu2 hbm hπm h1 h2 i


/-- The large-`N` arithmetic: `N e^{-c' C_c M log N} ≤ N^{-D} e^{-B p}` when `p ≤ P ≤ M`,
`P ≥ L⁴`. -/
theorem slow_local_arith {c' B D Cc : ℝ} (hc' : 0 < c') (hCc : 1 ≤ Cc) (hB : 0 < B) (hD : 0 < D) :
    ∃ N₄ : ℕ, ∀ N : ℕ, N₄ ≤ N → ∀ P p M : ℝ, lScale N ^ (4 : ℝ) ≤ P → p ≤ P → P ≤ M →
      (N : ℝ) * Real.exp (-(c' * (Cc * M) * Real.log N)) ≤
        (N : ℝ) ^ (-D) * Real.exp (-(B * p)) := by
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, ∀ N : ℕ, N₃ ≤ N → 42 * (D + 1) ≤ lScale N ^ (3 : ℝ) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (3 / 42 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (42 * (D + 1))
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.1 h2
    refine ⟨N₃, fun N hN => ?_⟩
    have := hN₃ N hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e : lScale N ^ (3 : ℝ) = (N : ℝ) ^ (3 / 42 : ℝ) := by
      unfold lScale; rw [← Real.rpow_mul hN0]; norm_num
    rw [e]; exact this
  refine ⟨max N₃ (max 2 ⌈Real.exp ((B + 1) / c')⌉₊), ?_⟩
  intro N hN P p M hP hpP hPM
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNe : ⌈Real.exp ((B + 1) / c')⌉₊ ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hlogN : (B + 1) / c' ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hl0 : 0 ≤ Real.log N := le_trans (by positivity) hlogN
  have hcl : B + 1 ≤ c' * Real.log N := by
    rw [div_le_iff₀ hc'] at hlogN; linarith
  -- `log N ≤ 42 L`
  have hlog42 : Real.log N ≤ 42 * lScale N := by
    have := Real.log_le_rpow_div hN0.le (show (0 : ℝ) < 1 / 42 by norm_num)
    have e : (N : ℝ) ^ (1 / 42 : ℝ) = lScale N := rfl
    rw [e] at this
    calc Real.log N ≤ lScale N / (1 / 42) := this
      _ = 42 * lScale N := by ring
  have hL4 : (D + 1) * Real.log N ≤ lScale N ^ (4 : ℝ) := by
    have h3 := hN₃ N hN3
    have e : lScale N ^ (4 : ℝ) = lScale N ^ (3 : ℝ) * lScale N := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one]
    rw [e]
    calc (D + 1) * Real.log N ≤ (D + 1) * (42 * lScale N) :=
          mul_le_mul_of_nonneg_left hlog42 (by linarith)
      _ = (42 * (D + 1)) * lScale N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hL0.le
  have hP0 : 0 ≤ P := (Real.rpow_nonneg hL0.le _).trans hP
  have hX : (D + 1) * Real.log N + B * p ≤ c' * (Cc * M) * Real.log N := by
    have h1 : c' * P * Real.log N ≤ c' * (Cc * M) * Real.log N := by
      have : P ≤ Cc * M := by nlinarith [hP0]
      have := mul_le_mul_of_nonneg_left this hc'.le
      exact mul_le_mul_of_nonneg_right this hl0
    have h2 : B * p ≤ B * P := mul_le_mul_of_nonneg_left hpP hB.le
    have h3 : (B + 1) * P ≤ c' * Real.log N * P := mul_le_mul_of_nonneg_right hcl hP0
    nlinarith
  rw [Real.rpow_def_of_pos hN0]
  have : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hN0).symm
  calc (N : ℝ) * Real.exp (-(c' * (Cc * M) * Real.log N))
      = Real.exp (Real.log N + -(c' * (Cc * M) * Real.log N)) := by
        rw [Real.exp_add, ← this]
    _ ≤ Real.exp (Real.log N * -D + -(B * p)) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add]

/-- At a local scale `z_* = 0`, so `𝒫 ≤ ℳ`. -/
theorem Pcal_le_Mcal_local {β : ℝ} {N : ℕ} (hN : 2 ≤ N) {U H : ℝ} (hU0 : 0 < U)
    (hH : H = (rangeOf β).Rsc N / min U 1) : (rangeOf β).Pcal N ≤ (rangeOf β).Mcal N H U := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hR0 : 0 < (rangeOf β).Rsc N := Real.rpow_pos_of_pos hL0 _
  have hm0 : 0 < min U 1 := lt_min hU0 one_pos
  have hlogR : Real.logb (lScale N) ((rangeOf β).Rsc N) = (rangeOf β).eR :=
    Real.logb_rpow hL0 hL.ne'
  have heR : (rangeOf β).eR = -(rangeOf β).zOff := by
    rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange]
  have hz : (rangeOf β).zStar N H U = 0 := by
    simp only [PathRange.zStar, hH, div_mul_cancel₀ _ hm0.ne', hlogR]; linarith
  unfold PathRange.Mcal
  rw [hz, neg_zero, Real.rpow_zero, mul_one]
  exact le_mul_of_one_le_right (by unfold PathRange.Pcal; positivity) (le_max_right _ _)

/-- `p = L^{a} ≤ 𝒫 = L^{eP}` (`a ≤ 5.0052 < 5.008` resp. `5.2082 < 5.211`). -/
theorem pLong_le_Pcal {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 2 ≤ N) :
    pLong β κ N ≤ (rangeOf β).Pcal N := by
  have hL : 1 < lScale N := one_lt_lScale hN
  unfold pLong PathRange.Pcal
  refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
  unfold rangeOf
  split_ifs with h
  · have := aExp_le_std h hκ.2
    norm_num [stdRange]; linarith
  · have := aExp_le_ext hβ.2 hκ.2
    norm_num [extRange]; linarith

end CoulombCutoff
