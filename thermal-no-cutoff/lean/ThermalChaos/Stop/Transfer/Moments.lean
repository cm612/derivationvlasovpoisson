module
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Stop.Shared.MarkPair
public import ThermalChaos.Stop.Shared.MarkPairBound
public import ThermalChaos.Stop.Shared.MarkedPairAssembly
public import ThermalChaos.Stop.Shared.MarkLaw
public import ThermalChaos.Partition.Marked

/-! Gate E2b, block A, A6 (`L²` bound and marked-position bound): proof file for `l2_bound` and
`marked_bound` of `Stop/Moments.lean` (plan `harness/blueprint/lean/StopProofs.lean`).
Helpers are prefixed `mo_`.  Uses the shared lemmas `pairWeight_ball`, `mark_pair_two_free`,
`marked_pair`, `markLawOn_probability`, `markedLaw_facts`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem mo_sign_abs (s : Sign) : |s.val| = 1 := by
  cases s <;> norm_num [Sign.val]

theorem mo_nonempty (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) :
    Nonempty (Position g) := by
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := measure_univ (μ := mu g ρ)
  rw [Set.univ_eq_empty_iff.2 h] at h1
  simp at h1

/-- `S^p ≤ 1 + Σ_{i<j} (q/r_ij)^p 1_{r_ij<q}` for `p > 0`. -/
theorem mo_sfun_pow_le (g : Geometry) {N : ℕ} (X : Fin N → Position g) (p : ℝ) (hp : 0 < p) :
    (Sfun g X)^p ≤ 1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, pairWeight g N p (X i) (X j) := by
  set T := ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, pairWeight g N p (X i) (X j) with hT
  have hTnn : 0 ≤ T := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => pairWeight_nonneg g N p (X i) (X j)
  have hsingle : ∀ i j : Fin N, i < j → pairWeight g N p (X i) (X j) ≤ T := by
    intro i j hij
    have h1 : pairWeight g N p (X i) (X j) ≤ ∑ j' ∈ Finset.Ioi i, pairWeight g N p (X i) (X j') :=
      Finset.single_le_sum (f := fun j' => pairWeight g N p (X i) (X j'))
        (fun j' _ => pairWeight_nonneg g N p (X i) (X j')) (Finset.mem_Ioi.2 hij)
    have h2 : (∑ j' ∈ Finset.Ioi i, pairWeight g N p (X i) (X j')) ≤ T :=
      Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.Ioi i', pairWeight g N p (X i') (X j'))
        (fun i' _ => Finset.sum_nonneg fun j' _ => pairWeight_nonneg g N p (X i') (X j'))
        (Finset.mem_univ i)
    exact h1.trans h2
  set X0 : ℝ := (1 + T) ^ (1 / p) with hX0
  have hX1 : 1 ≤ X0 := Real.one_le_rpow (by linarith) (by positivity)
  have hX0p : X0 ^ p = 1 + T := by
    rw [hX0, ← Real.rpow_mul (by linarith)]
    rw [show 1 / p * p = 1 by field_simp, Real.rpow_one]
  have hterm : ∀ i j : Fin N, (if i < j then q N / pairDist g X i j else 0) ≤ X0 := by
    intro i j
    split_ifs with hij
    · have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (lt_of_le_of_lt (Nat.zero_le _) (i.2))
      have hqpos : 0 < q N := by unfold q; have : (0:ℝ) < N := by exact_mod_cast hN
                                 positivity
      have hd : 0 ≤ pairDist g X i j := by
        unfold pairDist
        cases g <;> unfold distance <;> positivity
      by_cases hr : pairDist g X i j < q N
      · have hw : pairWeight g N p (X i) (X j) = (q N / pairDist g X i j)^p := by
          unfold pairWeight pairDist at *
          rw [if_pos hr]
        have hle : (q N / pairDist g X i j)^p ≤ 1 + T := by
          rw [← hw]; linarith [hsingle i j hij]
        calc q N / pairDist g X i j
            = (((q N / pairDist g X i j)^p) ^ p⁻¹) := by
              rw [Real.rpow_rpow_inv (div_nonneg hqpos.le hd) hp.ne']
          _ ≤ (1 + T) ^ p⁻¹ := Real.rpow_le_rpow (by positivity) hle (by positivity)
          _ = X0 := by rw [hX0, one_div]
      · have hq1 : q N / pairDist g X i j ≤ 1 :=
          div_le_one_of_le₀ (le_of_not_gt hr) hd
        linarith
    · linarith
  have hsup : (⨆ i : Fin N, ⨆ j : Fin N, if i < j then q N / pairDist g X i j else 0) ≤ X0 :=
    Real.iSup_le (fun i => Real.iSup_le (fun j => hterm i j) (by linarith)) (by linarith)
  have hSX0 : Sfun g X ≤ X0 := by
    unfold Sfun
    exact max_le hX1 hsup
  have hS0 : 0 ≤ Sfun g X := le_trans zero_le_one (by unfold Sfun; exact le_max_left _ _)
  calc (Sfun g X)^p ≤ X0 ^ p := Real.rpow_le_rpow hS0 hSX0 hp.le
    _ = 1 + T := hX0p

/-- Pair integral against `μ^{⊗N}` (two distinct coordinates, `p ∈ [0,3)`). -/
theorem mo_pair_int (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp3 : p < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ i j : Fin N, i ≠ j →
        ∫⁻ X, ENNReal.ofReal (pairWeight g N p (X i) (X j))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * (q N)^3) := by
  obtain ⟨C, hC, hb⟩ := pairWeight_ball g hg Cρ p hp0 hp3 hCρ
  refine ⟨C, hC, fun ρ hρ N hN i j hij => ?_⟩
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨x0⟩ := mo_nonempty g Cρ ρ hρ
  have hmW : Measurable (Function.uncurry fun x y : Position g => ENNReal.ofReal (pairWeight g N p x y)) :=
    ENNReal.measurable_ofReal.comp (pairWeight_meas g N p)
  have hrow : ∀ x : Fin N → Position g,
      ∫⁻ X, (fun _ => (1:ℝ≥0∞)) X ∂markLawOn g ρ (insert j (insert i (∅ : Finset (Fin N)))) x ≤ 1 := by
    intro x
    haveI := markLawOn_probability g Cρ ρ hρ (insert j (insert i (∅ : Finset (Fin N)))) x
    rw [lintegral_const, measure_univ, mul_one]
  have key := mark_pair_two_free g Cρ ρ hρ (fun _ => (1:ℝ≥0∞))
    (fun x y => ENNReal.ofReal (pairWeight g N p x y)) measurable_const hmW 1
    (ENNReal.ofReal (C * (q N)^3)) i j hij ∅ (fun _ => x0) (by simp) (by simp) hrow
    (fun x => hb ρ hρ N hN x)
  have hpi : markLawOn g ρ (∅ : Finset (Fin N)) (fun _ => x0) = Measure.pi (fun _ : Fin N => mu g ρ) := by
    unfold markLawOn; simp
  rw [hpi] at key
  simpa using key

/-- Composition with two coordinates (generic in the pair function, avoids unfolding it). -/
theorem mo_meas_comp {g : Geometry} {W : Position g → Position g → ℝ≥0∞} {N : ℕ} (hW : Measurable (Function.uncurry W))
    (i j : Fin N) : Measurable (fun X : Fin N → Position g => W (X i) (X j)) :=
  have hc : Measurable (fun X : Fin N → Position g => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  hW.comp hc

/-- Young inequality: `(P S)² ≤ P⁸ + S^{8/3}` for `P, S ≥ 0`. -/
theorem mo_young_real (P S : ℝ) (hP : 0 ≤ P) (hS : 0 ≤ S) :
    (P * S)^2 ≤ P^8 + S^((8:ℝ)/3) := by
  have hpq : (4:ℝ).HolderConjugate (4/3:ℝ) := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := Real.young_inequality_of_nonneg (a := P^2) (b := S^2) (p := 4) (q := 4/3)
    (by positivity) (by positivity) hpq
  have e1 : (P^2)^(4:ℝ) = P^8 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  have e2 : (S^2)^(4/3:ℝ) = S^((8:ℝ)/3) := by
    rw [← Real.rpow_natCast S 2, ← Real.rpow_mul hS]; norm_num
  rw [e1, e2] at h
  have h3 : (P * S)^2 = P^2 * S^2 := by ring
  rw [h3]
  linarith [pow_nonneg hP 8, Real.rpow_nonneg hS ((8:ℝ)/3)]

/-- The `P⁸` integrand as a `RowEstimate`-form indicator with `λ = 8 s β`. -/
theorem mo_pfun_pow8 (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) :
    ENNReal.ofReal ((Pfun g s β a ρ X)^8) =
      if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp ((8 * s.val * β) * Dval g a ρ X)) else 0 := by
  unfold Pfun
  split_ifs with h
  · rw [← Real.exp_natCast_mul]
    have e : ((8:ℕ):ℝ) * (s.val * β * Dval g a ρ X) = 8 * s.val * β * Dval g a ρ X := by
      push_cast; ring
    rw [e]
  · simp

/-- A6a, `eq:l2` (TeX L582-587): `∫ (P S)² ≤ C` uniformly in `ρ` and `N ≥ N₀`. -/
theorem l2_bound_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∫⁻ X, ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X)^2)
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C := by
  obtain ⟨ha0, ha1, hk, -, -⟩ := hrow
  obtain ⟨C2, hC2, hpair⟩ := mo_pair_int g hg Cρ hCρ (8/3) (by norm_num) (by norm_num)
  obtain ⟨Ck, hCk, N₀, hP⟩ := hk 0
  refine ⟨Ck + 1 + C2, by linarith, N₀, fun ρ hρ N hN hN2 => ?_⟩
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨x0⟩ := mo_nonempty g Cρ ρ hρ
  have habs : |8 * s.val * β| ≤ 8 * β := by
    rw [abs_mul, abs_mul, mo_sign_abs, abs_of_pos hβ]; norm_num
  have hPint : ∫⁻ X, ENNReal.ofReal ((Pfun g s β a ρ X)^8)
      ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal Ck := by
    have h := hP ρ hρ N hN (Nat.zero_le N) (fun _ => x0) (8 * s.val * β) habs
    rw [(markedLaw_facts g hg Cρ hCρ β hβ ρ hρ N 0 (fun _ => x0)).2.1] at h
    simp only [mo_pfun_pow8]
    exact h
  have hK := (hKernel_meas_even g hg a ha0 ha1 N).1
  have hPm : Measurable (fun X : Fin N → Position g => Pfun g s β a ρ X) :=
    Pfun_meas_of g s β Cρ a ρ hρ N hK
  have hmeas8 : Measurable (fun X : Fin N → Position g => ENNReal.ofReal ((Pfun g s β a ρ X)^8)) :=
    (hPm.pow_const 8).ennreal_ofReal
  have hW : Measurable (Function.uncurry fun x y : Position g => ENNReal.ofReal (pairWeight g N (8/3) x y)) :=
    ENNReal.measurable_ofReal.comp (pairWeight_meas g N (8/3))
  have hmpw : ∀ i j : Fin N, Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (pairWeight g N (8/3) (X i) (X j))) := fun i j =>
    mo_meas_comp hW i j
  have hpt : ∀ X : Fin N → Position g, ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X)^2) ≤
      ENNReal.ofReal ((Pfun g s β a ρ X)^8) +
        (1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (pairWeight g N (8/3) (X i) (X j))) := by
    intro X
    have hP0 : 0 ≤ Pfun g s β a ρ X := by unfold Pfun; split_ifs <;> positivity
    have hS1 : 1 ≤ Sfun g X := by unfold Sfun; exact le_max_left _ _
    have hY := mo_young_real (Pfun g s β a ρ X) (Sfun g X) hP0 (by linarith)
    have hS83 := mo_sfun_pow_le g X (8/3) (by norm_num)
    have hnn : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, pairWeight g N (8/3) (X i) (X j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pairWeight_nonneg g N _ (X i) (X j)
    have hdistr : ENNReal.ofReal (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, pairWeight g N (8/3) (X i) (X j))
        = ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (pairWeight g N (8/3) (X i) (X j)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
        pairWeight_nonneg g N _ (X i) (X j))]
      exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        pairWeight_nonneg g N _ (X i) (X j))
    calc ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X)^2)
        ≤ ENNReal.ofReal ((Pfun g s β a ρ X)^8 + (1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
            pairWeight g N (8/3) (X i) (X j))) :=
          ENNReal.ofReal_le_ofReal (by linarith [hY, hS83])
      _ = ENNReal.ofReal ((Pfun g s β a ρ X)^8) + ENNReal.ofReal (1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
            pairWeight g N (8/3) (X i) (X j)) :=
          ENNReal.ofReal_add (by positivity) (by linarith)
      _ ≤ _ := by
          gcongr
          rw [ENNReal.ofReal_add zero_le_one hnn, ENNReal.ofReal_one, hdistr]
  have hlint : ∫⁻ X, (ENNReal.ofReal ((Pfun g s β a ρ X)^8) +
      (1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (pairWeight g N (8/3) (X i) (X j))))
      ∂(Measure.pi fun _ : Fin N => mu g ρ)
      = (∫⁻ X, ENNReal.ofReal ((Pfun g s β a ρ X)^8) ∂(Measure.pi fun _ : Fin N => mu g ρ))
        + (1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
            ∫⁻ X, ENNReal.ofReal (pairWeight g N (8/3) (X i) (X j)) ∂(Measure.pi fun _ : Fin N => mu g ρ)) := by
    have hmsum : Measurable (fun X : Fin N → Position g =>
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (pairWeight g N (8/3) (X i) (X j))) :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hmpw i j
    rw [lintegral_add_left hmeas8, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hmpw i j))]
    congr 1
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [lintegral_finsetSum (Finset.Ioi i) (fun j _ => hmpw i j)]
  have hreal : ((N:ℝ) * ((N:ℝ) * (C2 * (q N)^3))) ≤ C2 := by
    have hNq : (N:ℝ) * q N = 1 := by
      have : (N:ℝ) ≠ 0 := by
        have : 0 < N := by omega
        exact_mod_cast this.ne'
      unfold q; field_simp
    have hq1 : q N ≤ 1 := by
      unfold q
      have : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      exact inv_le_one_of_one_le₀ this
    have e : (N:ℝ) * ((N:ℝ) * (C2 * (q N)^3)) = C2 * q N * ((N:ℝ) * q N)^2 := by ring
    rw [e, hNq, one_pow, mul_one]
    nlinarith
  have hsumle : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫⁻ X, ENNReal.ofReal (pairWeight g N (8/3) (X i) (X j)) ∂(Measure.pi fun _ : Fin N => mu g ρ)
      ≤ ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (C2 * (q N)^3) :=
    Finset.sum_le_sum fun i _ => le_trans
      (Finset.sum_le_sum fun j hj => hpair ρ hρ N hN2 i j (ne_of_lt (Finset.mem_Ioi.1 hj)))
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hconst : ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (C2 * (q N)^3)
      = ENNReal.ofReal ((N:ℝ) * ((N:ℝ) * (C2 * (q N)^3))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ENNReal.ofReal_natCast]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∫⁻ X, ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X)^2) ∂(Measure.pi fun _ : Fin N => mu g ρ)
      ≤ ∫⁻ X, (ENNReal.ofReal ((Pfun g s β a ρ X)^8) +
        (1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (pairWeight g N (8/3) (X i) (X j))))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) := lintegral_mono hpt
    _ = _ := hlint
    _ ≤ ENNReal.ofReal Ck + (1 + ENNReal.ofReal C2) :=
        add_le_add hPint (add_le_add le_rfl (hsumle.trans (hconst.le.trans
          (ENNReal.ofReal_le_ofReal hreal))))
    _ = ENNReal.ofReal (Ck + 1 + C2) := by
        rw [ENNReal.ofReal_add (by linarith) hC2.le, ENNReal.ofReal_add hCk.le zero_le_one,
          ENNReal.ofReal_one]
        ring

/-- Pair weight written with `pairDist` (definitional unfolding only). -/
theorem mo_pw_eq (g : Geometry) (N : ℕ) (p : ℝ) {M : ℕ} (X : Fin M → Position g) (i j : Fin M) :
    pairWeight g N p (X i) (X j) =
      if pairDist g X i j < q N then (q N / pairDist g X i j)^p else 0 := rfl

theorem mo_pairDist_nonneg (g : Geometry) {M : ℕ} (X : Fin M → Position g) (i j : Fin M) :
    0 ≤ pairDist g X i j := by
  unfold pairDist
  cases g <;> unfold distance <;> positivity

theorem mo_meas_comp_real {g : Geometry} {W : Position g → Position g → ℝ} {N : ℕ}
    (hW : Measurable (Function.uncurry W)) (i j : Fin N) :
    Measurable (fun X : Fin N → Position g => W (X i) (X j)) := by
  have hc : Measurable (fun X : Fin N → Position g => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact hW.comp hc

/-- Pointwise bound of the marked integrand by the `P` term plus the pair terms. -/
theorem mo_pointwise_marks (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (p : ℝ) (hp : 0 < p) (X : Fin N → Position g) :
    ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^p) ≤ ENNReal.ofReal (Pfun g s β a ρ X) +
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        ENNReal.ofReal (Pfun g s β a ρ X * pairWeight g N p (X i) (X j)) := by
  have hP0 : 0 ≤ Pfun g s β a ρ X := by unfold Pfun; split_ifs <;> positivity
  have hS := mo_sfun_pow_le g X p hp
  have hT : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, pairWeight g N p (X i) (X j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pairWeight_nonneg g N p (X i) (X j)
  have hdistr : ENNReal.ofReal (Pfun g s β a ρ X * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      pairWeight g N p (X i) (X j)) = ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        ENNReal.ofReal (Pfun g s β a ρ X * pairWeight g N p (X i) (X j)) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hP0
      (Finset.sum_nonneg fun j _ => pairWeight_nonneg g N p (X i) (X j)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hP0
      (pairWeight_nonneg g N p (X i) (X j)))]
  calc ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^p)
      ≤ ENNReal.ofReal (Pfun g s β a ρ X * (1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          pairWeight g N p (X i) (X j))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hS hP0)
    _ = ENNReal.ofReal (Pfun g s β a ρ X) + ENNReal.ofReal (Pfun g s β a ρ X * ∑ i : Fin N,
          ∑ j ∈ Finset.Ioi i, pairWeight g N p (X i) (X j)) := by
        rw [mul_add, mul_one, ENNReal.ofReal_add hP0 (mul_nonneg hP0 hT)]
    _ = _ := by rw [hdistr]

/-- A6b, `eq:marked` (TeX L588-599). -/
theorem marked_bound_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (p : ℝ) (hp : p = 1/2 ∨ p = 1) (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → k ≤ N → ∀ x : Fin N → Position g, MarksDistinct g k x →
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^p) ∂markedLaw g ρ k x ≤
          ENNReal.ofReal (Ck * (1 + ∑ i : Fin N, ∑ j : Fin N,
            if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧ pairDist g x i j < q N
            then (q N / pairDist g x i j)^p else 0)) := by
  have hrow' := hrow
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have hp3 : 0 ≤ p ∧ p ≤ 3/2 := by rcases hp with rfl | rfl <;> norm_num
  obtain ⟨ha0, ha1, hk, -, -⟩ := hrow
  obtain ⟨Ck1, hCk1, N₁, hP1⟩ := hk k
  obtain ⟨Ck2, hCk2, N₂, hP2⟩ := marked_pair g hg s β Cρ a hβ hCρ hrow' p hp3 k
  refine ⟨Ck1 + Ck2, by linarith, max N₁ N₂, fun ρ hρ N hN hN2 hkN x _ => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hK := (hKernel_meas_even g hg a ha0 ha1 N).1
  have hPm : Measurable (fun X : Fin N → Position g => Pfun g s β a ρ X) :=
    Pfun_meas_of g s β Cρ a ρ hρ N hK
  have hWr : Measurable (Function.uncurry (pairWeight g N p)) := pairWeight_meas g N p
  set ML := markedLaw g ρ k x with hMLdef
  -- the `P` term
  have hPterm : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂ML ≤ ENNReal.ofReal Ck1 := by
    have habs : |s.val * β| ≤ 8 * β := by
      rw [abs_mul, mo_sign_abs, abs_of_pos hβ]; linarith
    have h := hP1 ρ hρ N hN1 hkN x (s.val * β) habs
    have e : ∀ X : Fin N → Position g, ENNReal.ofReal (Pfun g s β a ρ X) =
        if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (s.val * β * Dval g a ρ X)) else 0 := by
      intro X; unfold Pfun; split_ifs <;> simp
    simp only [e]
    exact h
  -- marks as a `markLawOn`
  have hML : ML = markLawOn g ρ (Finset.univ.filter fun i : Fin N => (i : ℕ) < k) x := by
    rw [hMLdef]
    unfold markedLaw markLawOn
    congr 1
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hGnn : ∀ i j : Fin N, 0 ≤ (if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧ pairDist g x i j < q N
      then (q N / pairDist g x i j)^p else 0) := by
    intro i j
    split_ifs with h
    · exact Real.rpow_nonneg (div_nonneg (by unfold q; positivity) (mo_pairDist_nonneg g x i j)) _
    · exact le_rfl
  have hP0all : ∀ X : Fin N → Position g, 0 ≤ Pfun g s β a ρ X := fun X => by
    unfold Pfun; split_ifs <;> positivity
  have hPm' : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X)) :=
    hPm.ennreal_ofReal
  have hmeasPW : ∀ i j : Fin N, Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X * pairWeight g N p (X i) (X j))) := fun i j =>
    (hPm.mul (mo_meas_comp_real hWr i j)).ennreal_ofReal
  -- per pair bound
  have hpair : ∀ i j : Fin N, i < j →
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * pairWeight g N p (X i) (X j)) ∂ML ≤
        ENNReal.ofReal (Ck1 * (if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧ pairDist g x i j < q N
          then (q N / pairDist g x i j)^p else 0)) + ENNReal.ofReal (Ck2 * (q N)^3) := by
    intro i j hij
    by_cases hcase : (i : ℕ) < k ∧ (j : ℕ) < k
    · obtain ⟨hik, hjk⟩ := hcase
      have h1 : ∀ᵐ X ∂ML, X i = x i := by
        rw [hML]; exact markLawOn_ae g Cρ ρ hρ _ x i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hik⟩)
      have h2 : ∀ᵐ X ∂ML, X j = x j := by
        rw [hML]; exact markLawOn_ae g Cρ ρ hρ _ x j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjk⟩)
      have hae : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * pairWeight g N p (X i) (X j)) ∂ML
          = ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * pairWeight g N p (x i) (x j)) ∂ML := by
        apply lintegral_congr_ae
        filter_upwards [h1, h2] with X hX1 hX2
        rw [hX1, hX2]
      have hc : pairWeight g N p (x i) (x j) = (if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧
          pairDist g x i j < q N then (q N / pairDist g x i j)^p else 0) := by
        rw [mo_pw_eq]
        by_cases hr : pairDist g x i j < q N <;> simp [hr, hik, hjk, hij]
      rw [hae]
      simp only [hc]
      have hcnn := hGnn i j
      calc ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * (if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧
            pairDist g x i j < q N then (q N / pairDist g x i j)^p else 0)) ∂ML
          = ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * ENNReal.ofReal (if (i : ℕ) < k ∧ (j : ℕ) < k ∧
              i < j ∧ pairDist g x i j < q N then (q N / pairDist g x i j)^p else 0) ∂ML :=
            lintegral_congr fun X => ENNReal.ofReal_mul (hP0all X)
        _ = (∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂ML) * ENNReal.ofReal (if (i : ℕ) < k ∧
              (j : ℕ) < k ∧ i < j ∧ pairDist g x i j < q N then (q N / pairDist g x i j)^p else 0) :=
            lintegral_mul_const _ hPm'
        _ ≤ ENNReal.ofReal Ck1 * ENNReal.ofReal (if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧
              pairDist g x i j < q N then (q N / pairDist g x i j)^p else 0) :=
            by gcongr
        _ = ENNReal.ofReal (Ck1 * (if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧ pairDist g x i j < q N
              then (q N / pairDist g x i j)^p else 0)) := (ENNReal.ofReal_mul hCk1.le).symm
        _ ≤ _ := le_self_add
    · have hk' : k ≤ (i : ℕ) ∨ k ≤ (j : ℕ) := by
        by_contra hcon
        push_neg at hcon
        exact hcase ⟨hcon.1, hcon.2⟩
      have hmp := hP2 ρ hρ N hN2' hN2 hkN x i j hij hk'
      simp only [mo_pw_eq]
      exact hmp.trans (le_add_of_nonneg_left zero_le)
  -- summation
  have hNq : (N:ℝ) * q N = 1 := by
    have : (N:ℝ) ≠ 0 := by
      have : 0 < N := by omega
      exact_mod_cast this.ne'
    unfold q; field_simp
  have hq1 : q N ≤ 1 := by
    unfold q
    have : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    exact inv_le_one_of_one_le₀ this
  set A := ∑ i : Fin N, ∑ j : Fin N, (if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧ pairDist g x i j < q N
            then (q N / pairDist g x i j)^p else 0) with hAdef
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hGnn i j
  have hA : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (Ck1 * (if (i : ℕ) < k ∧ (j : ℕ) < k ∧
        i < j ∧ pairDist g x i j < q N then (q N / pairDist g x i j)^p else 0))
      ≤ ENNReal.ofReal (Ck1 * A) := by
    calc _ ≤ ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (Ck1 * (if (i : ℕ) < k ∧ (j : ℕ) < k ∧
            i < j ∧ pairDist g x i j < q N then (q N / pairDist g x i j)^p else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ENNReal.ofReal (∑ i : Fin N, ∑ j : Fin N, Ck1 * (if (i : ℕ) < k ∧ (j : ℕ) < k ∧
            i < j ∧ pairDist g x i j < q N then (q N / pairDist g x i j)^p else 0)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg hCk1.le (hGnn i j))]
          exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_sum_of_nonneg (fun j _ =>
            mul_nonneg hCk1.le (hGnn i j))).symm
      _ = ENNReal.ofReal (Ck1 * A) := by
          rw [hAdef, Finset.mul_sum]
          simp only [Finset.mul_sum]
  have hB : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (Ck2 * (q N)^3) ≤ ENNReal.ofReal Ck2 := by
    have hreal : ((N:ℝ) * ((N:ℝ) * (Ck2 * (q N)^3))) ≤ Ck2 := by
      have e : (N:ℝ) * ((N:ℝ) * (Ck2 * (q N)^3)) = Ck2 * q N * ((N:ℝ) * q N)^2 := by ring
      rw [e, hNq, one_pow, mul_one]
      nlinarith
    calc _ ≤ ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (Ck2 * (q N)^3) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ENNReal.ofReal ((N:ℝ) * ((N:ℝ) * (Ck2 * (q N)^3))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ENNReal.ofReal_natCast]
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal Ck2 := ENNReal.ofReal_le_ofReal hreal
  calc ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^p) ∂ML
      ≤ ∫⁻ X, (ENNReal.ofReal (Pfun g s β a ρ X) + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          ENNReal.ofReal (Pfun g s β a ρ X * pairWeight g N p (X i) (X j))) ∂ML :=
        lintegral_mono fun X => mo_pointwise_marks g s β a ρ p hp0 X
    _ = (∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂ML) + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * pairWeight g N p (X i) (X j)) ∂ML := by
        rw [lintegral_add_left hPm', lintegral_finsetSum _ (fun i _ =>
          Finset.measurable_sum _ fun j _ => hmeasPW i j)]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
        rw [lintegral_finsetSum (Finset.Ioi i) (fun j _ => hmeasPW i j)]
    _ ≤ ENNReal.ofReal Ck1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          (ENNReal.ofReal (Ck1 * (if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧ pairDist g x i j < q N
            then (q N / pairDist g x i j)^p else 0)) + ENNReal.ofReal (Ck2 * (q N)^3)) :=
        add_le_add hPterm (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          hpair i j (Finset.mem_Ioi.1 hj))
    _ = ENNReal.ofReal Ck1 + (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (Ck1 *
          (if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧ pairDist g x i j < q N
            then (q N / pairDist g x i j)^p else 0)) +
          ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (Ck2 * (q N)^3)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ ENNReal.ofReal Ck1 + (ENNReal.ofReal (Ck1 * A) + ENNReal.ofReal Ck2) :=
        add_le_add le_rfl (add_le_add hA hB)
    _ = ENNReal.ofReal (Ck1 + (Ck1 * A + Ck2)) := by
        rw [ENNReal.ofReal_add hCk1.le (by positivity), ENNReal.ofReal_add (by positivity) hCk2.le]
    _ ≤ ENNReal.ofReal ((Ck1 + Ck2) * (1 + A)) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)

end ThermalChaos.StopProofs

