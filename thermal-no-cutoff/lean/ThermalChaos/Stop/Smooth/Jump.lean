module
public import ThermalChaos.Stop.Smooth.Tail
public import ThermalChaos.Stop.Smooth.Rows
public import ThermalChaos.Stop.Smooth.Moments
public import ThermalChaos.Stop.Shared.MarkPairBound
public import ThermalChaos.Stop.Shared.MarkedPairAssembly
public import ThermalChaos.Stop.Shared.Symmetry
public import ThermalChaos.Stop.Shared.Arithmetic
public import ThermalChaos.Stop.Velocity.Assembly
public import ThermalChaos.Stop.Shared.PairMeasurable

/-! Gate E2b, block A.  Jump part of the smooth energy derivative (TeX L691-697): `ldot_jump_core`
(plan lemma, `harness/blueprint/lean/StopProofs.lean`), the pair estimate with `mark_pair_two_free`
(`S = ∅`, `W = ofReal pairWeight` with `p = 1`, `P = ofReal (Pfun * sqrt D)`).  The row bound for `P`
uses `P ≤ Pfun² + D`, `tail_Pfun_sq` with `RowEstimate (1)` (`k = 2`, `λ = 2 s β`) and
`L_gradient_moments (4)`; the marks `{i,j}` are moved to the prefix form by `markLawOn_prefix`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- `dLvec` is equivariant under permutations of the positions. -/
theorem lj_dLvec_perm (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) (π : Equiv.Perm (Fin N)) (l : Fin N) :
    dLvec g a ρ (fun j => X (π j)) l = dLvec g a ρ X (π l) := by
  unfold dLvec
  congr 1
  simp only [Finset.sum_filter]
  refine Fintype.sum_equiv π _ _ (fun j => ?_)
  by_cases hj : j = l
  · subst hj; simp
  · simp [hj]

theorem lj_D_perm (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) (π : Equiv.Perm (Fin N)) :
    ∑ l, ‖dLvec g a ρ (fun j => X (π j)) l‖^2 = ∑ l, ‖dLvec g a ρ X l‖^2 := by
  simp only [lj_dLvec_perm]
  exact Equiv.sum_comp π (fun l => ‖dLvec g a ρ X l‖^2)

theorem lj_P_meas (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ)
    (hK : Measurable (hKernel g a N)) :
    Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2))) := by
  have hD : Measurable (fun X : Fin N → Position g => ∑ l, ‖dLvec g a ρ X l‖^2) :=
    Finset.measurable_sum _ fun l _ => (StopSmoothProofs.dLvec_measurable g hg Cρ a hCρ ha ρ hρ l).norm.pow_const 2
  exact ((Pfun_meas_of g s β Cρ a ρ hρ N hK).mul hD.sqrt).ennreal_ofReal

theorem lj_pointwise (p r : ℝ) (hr0 : 0 ≤ r) : p * Real.sqrt r ≤ p ^ 2 + r := by
  have hs := Real.sq_sqrt hr0
  nlinarith [sq_nonneg (p - Real.sqrt r), sq_nonneg p, Real.sqrt_nonneg r]

/-- The row bound for `P` on the marks `S` (`|S| = 2`). -/
theorem lj_row (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ S : Finset (Fin N), S.card = 2 → ∀ x : Fin N → Position g,
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2))
          ∂markLawOn g ρ S x ≤ ENNReal.ofReal C := by
  classical
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨C1, hC1, n1, h1⟩ := hrow.2.2.1 2
  obtain ⟨c4, C4, hc4, hC4, n4, h4⟩ := StopSmoothProofs.L_gradient_moments_proof g hg β Cρ a hβ hCρ ha ha'
  refine ⟨C1 + C4, by positivity, max n1 n4, fun ρ hρ N hN hN2 S hS x => ?_⟩
  let _ := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨hK, hEven⟩ := hKernel_meas_even g hg a ha ha' N
  have hmf := lj_P_meas g hg s β Cρ a hCρ ha ρ hρ N hK
  have hsym : ∀ (π : Equiv.Perm (Fin N)) (X : Fin N → Position g),
      ENNReal.ofReal (Pfun g s β a ρ (fun j => X (π j)) * Real.sqrt (∑ l, ‖dLvec g a ρ (fun j => X (π j)) l‖^2))
        = ENNReal.ofReal (Pfun g s β a ρ X * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2)) := by
    intro π X
    rw [Pfun_perm_of g s β a ρ X π hEven, lj_D_perm]
  obtain ⟨x', he⟩ := markLawOn_prefix g Cρ ρ hρ S x _ hmf hsym
  rw [hS] at he
  rw [he]
  have hlam : |2 * (s.val * β)| ≤ 8 * β := by
    rw [abs_le]
    cases s <;> simp [Sign.val] <;> constructor <;> linarith
  have hk : 2 ≤ N := hN2
  have hA : ∀ X : Fin N → Position g,
      ENNReal.ofReal (Pfun g s β a ρ X * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2)) ≤
        ENNReal.ofReal (Pfun g s β a ρ X ^ 2) + ENNReal.ofReal (∑ l, ‖dLvec g a ρ X l‖^2) := by
    intro X
    have hD : (0:ℝ) ≤ ∑ l, ‖dLvec g a ρ X l‖^2 := by positivity
    rw [← ENNReal.ofReal_add (sq_nonneg _) hD]
    exact ENNReal.ofReal_le_ofReal (lj_pointwise _ _ hD)
  have hmeasA : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X ^ 2)) :=
    (((Pfun_meas_of g s β Cρ a ρ hρ N hK).pow_const 2)).ennreal_ofReal
  have hmeasD : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (∑ l, ‖dLvec g a ρ X l‖^2)) :=
    (Finset.measurable_sum _ fun l _ => (StopSmoothProofs.dLvec_measurable g hg Cρ a hCρ ha ρ hρ l).norm.pow_const 2).ennreal_ofReal
  calc ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2)) ∂markedLaw g ρ 2 x'
      ≤ ∫⁻ X, (ENNReal.ofReal (Pfun g s β a ρ X ^ 2) + ENNReal.ofReal (∑ l, ‖dLvec g a ρ X l‖^2))
          ∂markedLaw g ρ 2 x' := lintegral_mono hA
    _ = (∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X ^ 2) ∂markedLaw g ρ 2 x') +
          ∫⁻ X, ENNReal.ofReal (∑ l, ‖dLvec g a ρ X l‖^2) ∂markedLaw g ρ 2 x' := by
        rw [lintegral_add_left hmeasA]
    _ ≤ ENNReal.ofReal C1 + ENNReal.ofReal C4 := by
        gcongr
        · have hc : ∀ X : Fin N → Position g, ENNReal.ofReal (Pfun g s β a ρ X ^ 2) =
              (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (2 * (s.val * β) * Dval g a ρ X)) else 0) := by
            intro X
            exact tail_Pfun_sq g s β a ρ X
          simp_rw [hc]
          exact h1 ρ hρ N (le_trans (le_max_left _ _) hN) hk x' (2 * (s.val * β)) hlam
        · exact (h4 ρ hρ N (le_trans (le_max_right _ _) hN) hN2).2.2.2 x'
    _ = ENNReal.ofReal (C1 + C4) := by
        rw [ENNReal.ofReal_add hC1.le hC4.le]

/-- `ldot_jump_core` (plan lemma of `harness/blueprint/lean/StopProofs.lean`): the sum over pairs
`i < j` of the weighted `P |d|` integrals is `≤ C / N`. -/
theorem ldot_jump_core (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          ∫⁻ X, Set.indicator {X : Fin N → Position g | pairDist g X i j < q N}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (q N / pairDist g X i j) *
              Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2)))
            X ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C / N) := by
  classical
  obtain ⟨Cr, hCr, nr, hr⟩ := lj_row g hg s β Cρ a hβ hCρ hrow
  obtain ⟨B0, hB0, hb⟩ := pairWeight_ball g hg Cρ 1 zero_le_one (by norm_num) hCρ
  refine ⟨Cr * B0, mul_pos hCr hB0, nr, fun ρ hρ N hN hN2 => ?_⟩
  let _ := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨x0⟩ := tail_nonempty g Cρ ρ hρ
  obtain ⟨hK, hEven⟩ := hKernel_meas_even g hg a hrow.1 hrow.2.1 N
  have hmP := lj_P_meas g hg s β Cρ a hCρ hrow.1 ρ hρ N hK
  have hmW : Measurable (Function.uncurry fun x y : Position g => ENNReal.ofReal (pairWeight g N 1 x y)) :=
    ENNReal.measurable_ofReal.comp (pairWeight_meas g N 1)
  set P : (Fin N → Position g) → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (Pfun g s β a ρ X * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2)) with hPdef
  set W : Position g → Position g → ℝ≥0∞ := fun x y => ENNReal.ofReal (pairWeight g N 1 x y) with hWdef
  -- pointwise identity of the integrand
  have hid : ∀ i j : Fin N, i < j → ∀ X : Fin N → Position g,
      Set.indicator {X : Fin N → Position g | pairDist g X i j < q N}
          (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (q N / pairDist g X i j) *
            Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2))) X = P X * W (X i) (X j) := by
    intro i j _ X
    have hnn : 0 ≤ Pfun g s β a ρ X * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2) :=
      mul_nonneg (tail_Pfun_nonneg g s β a ρ X) (Real.sqrt_nonneg _)
    by_cases h : pairDist g X i j < q N
    · rw [Set.indicator_of_mem (show X ∈ {X : Fin N → Position g | pairDist g X i j < q N} from h)]
      have hw : W (X i) (X j) = ENNReal.ofReal (q N / pairDist g X i j) := by
        simp only [hWdef]
        unfold pairWeight pairDist at *
        rw [if_pos h, Real.rpow_one]
      rw [hw, hPdef]
      simp only
      rw [← ENNReal.ofReal_mul hnn]
      congr 1
      ring
    · rw [Set.indicator_of_notMem (show X ∉ {X : Fin N → Position g | pairDist g X i j < q N} from h)]
      have hw : W (X i) (X j) = 0 := by
        simp only [hWdef]
        unfold pairWeight pairDist at *
        rw [if_neg h]
        simp
      rw [hw, mul_zero]
  -- one pair
  have hpair : ∀ i j : Fin N, i < j →
      ∫⁻ X, Set.indicator {X : Fin N → Position g | pairDist g X i j < q N}
          (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (q N / pairDist g X i j) *
            Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2)))
          X ∂(Measure.pi fun _ : Fin N => mu g ρ)
        ≤ ENNReal.ofReal (Cr * (B0 * (q N)^3)) := by
    intro i j hij
    have hne : i ≠ j := hij.ne
    have hcard : (insert j (insert i (∅ : Finset (Fin N)))).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne.symm]), Finset.card_insert_of_notMem (by simp),
        Finset.card_empty]
    have hrowP : ∀ x : Fin N → Position g,
        ∫⁻ X, P X ∂markLawOn g ρ (insert j (insert i (∅ : Finset (Fin N)))) x ≤ ENNReal.ofReal Cr :=
      fun x => hr ρ hρ N hN hN2 _ hcard x
    have key := mark_pair_two_free g Cρ ρ hρ P W hmP hmW (ENNReal.ofReal Cr)
      (ENNReal.ofReal (B0 * (q N)^3)) i j hne ∅ (fun _ => x0) (by simp) (by simp) hrowP
      (fun x => hb ρ hρ N hN2 x)
    have hpi : markLawOn g ρ (∅ : Finset (Fin N)) (fun _ => x0) = Measure.pi (fun _ : Fin N => mu g ρ) := by
      unfold markLawOn; simp
    rw [hpi] at key
    have hcongr : (∫⁻ X, Set.indicator {X : Fin N → Position g | pairDist g X i j < q N}
          (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (q N / pairDist g X i j) *
            Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2))) X ∂(Measure.pi fun _ : Fin N => mu g ρ))
        = ∫⁻ X, P X * W (X i) (X j) ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
      lintegral_congr fun X => hid i j hij X
    rw [hcongr]
    refine le_trans key (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hCr.le]
  -- sum over pairs
  have hcount : ∀ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫⁻ X, Set.indicator {X : Fin N → Position g | pairDist g X i j < q N}
          (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (q N / pairDist g X i j) *
            Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2)))
          X ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ∑ j : Fin N, ENNReal.ofReal (Cr * (B0 * (q N)^3)) := by
    intro i
    calc ∑ j ∈ Finset.Ioi i, _ ≤ ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (Cr * (B0 * (q N)^3)) :=
          Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_Ioi.mp hj)
      _ ≤ ∑ j : Fin N, ENNReal.ofReal (Cr * (B0 * (q N)^3)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  refine le_trans (Finset.sum_le_sum fun i _ => hcount i) (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul hN0]
  congr 1
  have h23 := N2q3 N hN2
  calc (N:ℝ) * ((N:ℝ) * (Cr * (B0 * (q N)^3))) = Cr * B0 * ((N:ℝ)^2 * (q N)^3) := by ring
    _ = Cr * B0 * (N:ℝ)⁻¹ := by rw [h23]
    _ = Cr * B0 / N := by ring

theorem lj_G_meas (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (i j : Fin N) :
    Measurable (fun X : Fin N → Position g => Set.indicator {X : Fin N → Position g | pairDist g X i j < q N}
      (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (q N / pairDist g X i j) *
        Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2))) X) := by
  have hK := (hKernel_meas_even g hg a ha ha' N).1
  have hD : Measurable (fun X : Fin N → Position g => ∑ l, ‖dLvec g a ρ X l‖^2) :=
    Finset.measurable_sum _ fun l _ => (StopSmoothProofs.dLvec_measurable g hg Cρ a hCρ ha ρ hρ l).norm.pow_const 2
  have hf : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X * (q N / pairDist g X i j) *
        Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2))) :=
    ((((Pfun_meas_of g s β Cρ a ρ hρ N hK).mul (measurable_const.div (pmz_pairDist_pos g N i j))).mul
      hD.sqrt)).ennreal_ofReal
  exact hf.indicator (measurableSet_lt (pmz_pairDist_pos g N i j) measurable_const)

theorem lj_J_sum (g : Geometry) {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Position g) :
    Jval g X = ∑ i, ∑ j ∈ Finset.Ioi i, max (q N / pairDist g X i j - 1) 0 := by
  unfold Jval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [q_jKernel_eq g N hN]
  rfl

/-- On `¬TwoClosePairs` with `J > 0`: `S ≤ 2 Σ_{i<j} 1_{r_ij<q} q/r_ij`. -/
theorem lj_S_le (g : Geometry) {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Position g)
    (h2 : ¬ TwoClosePairs g X) (hJ : 0 < Jval g X) :
    Sfun g X ≤ 2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      (if pairDist g X i j < q N then q N / pairDist g X i j else 0) := by
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hite_nn : ∀ i j : Fin N, 0 ≤ (if pairDist g X i j < q N then q N / pairDist g X i j else 0) := by
    intro i j
    split_ifs with h
    · exact div_nonneg hq0 (pairDist_nonneg g X i j)
    · exact le_rfl
  have hterm : ∀ i j : Fin N, max (q N / pairDist g X i j - 1) 0 ≤
      (if pairDist g X i j < q N then q N / pairDist g X i j else 0) := by
    intro i j
    split_ifs with h
    · exact max_le (by linarith [div_nonneg hq0 (pairDist_nonneg g X i j)])
        (div_nonneg hq0 (pairDist_nonneg g X i j))
    · have h1 : q N / pairDist g X i j ≤ 1 :=
        div_le_one_of_le₀ (not_lt.mp h) (pairDist_nonneg g X i j)
      exact max_le (by linarith) le_rfl
  set T := ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      (if pairDist g X i j < q N then q N / pairDist g X i j else 0) with hTdef
  have hJT : Jval g X ≤ T := by
    rw [lj_J_sum g hN X]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hterm_le : ∀ i j : Fin N, i < j →
      (if pairDist g X i j < q N then q N / pairDist g X i j else 0) ≤ T := by
    intro i j hij
    calc (if pairDist g X i j < q N then q N / pairDist g X i j else 0)
        ≤ ∑ j' ∈ Finset.Ioi i, (if pairDist g X i j' < q N then q N / pairDist g X i j' else 0) :=
          Finset.single_le_sum (f := fun j' => (if pairDist g X i j' < q N then q N / pairDist g X i j' else 0))
            (fun j' _ => hite_nn i j') (Finset.mem_Ioi.mpr hij)
      _ ≤ T :=
          Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.Ioi i',
              (if pairDist g X i' j' < q N then q N / pairDist g X i' j' else 0))
            (fun i' _ => Finset.sum_nonneg fun j' _ => hite_nn i' j') (Finset.mem_univ i)
  have hT1 : 1 < T := by
    by_contra hcon
    push_neg at hcon
    have hz : Jval g X = 0 := by
      rw [lj_J_sum g hN X]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ioi] at hj
      apply max_eq_right
      have h1 : q N / pairDist g X i j ≤ 1 := by
        by_cases h : pairDist g X i j < q N
        · have := hterm_le i j hj
          rw [if_pos h] at this
          linarith
        · exact div_le_one_of_le₀ (not_lt.mp h) (pairDist_nonneg g X i j)
      linarith
    linarith
  have hS := jval_eq_sfun_sub_one g X h2
  linarith

theorem Ldot_jump_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t
          (fun Y => Set.indicator {Y | 0 < Jlive g Y}
            (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) / N) := by
  classical
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨Cv, hCv, hv⟩ := velocity_integration_proof g hg s β Cρ hβ hCρ
  obtain ⟨Nv, hNv⟩ := hv a ha ha'
  obtain ⟨Cc, hCc, Nc, hc⟩ := ldot_jump_core g hg s β Cρ a hβ hCρ hrow
  refine ⟨Cv * (2 * Cc), mul_pos hCv (by linarith), max Nv Nc, fun A hA ρ heq N hN hN2 M hM t ht => ?_⟩
  have hρ := heq.density
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  set Y : (Fin N → Position g) → ℝ≥0∞ := fun X =>
    Set.indicator {X : Fin N → Position g | 0 < Jval g X} (fun _ => (1:ℝ≥0∞)) X with hYdef
  have hYm : Measurable Y := measurable_const.indicator (measurableSet_lt measurable_const (pmz_Jval g N))
  have hd : Measurable (fun X : Fin N → Position g => dLvec g a ρ X) :=
    measurable_pi_iff.mpr (fun i => StopSmoothProofs.dLvec_measurable g hg Cρ a hCρ ha ρ hρ i)
  have hcl := (hNv ρ heq N (le_trans (le_max_left _ _) hN) hN2 M A hM hA t ht).2 Y
    (fun X => dLvec g a ρ X) hYm hd
  beta_reduce at hcl
  have hfun : (fun Y' : Config g N => Set.indicator {Y' | 0 < Jlive g Y'}
      (fun Y' => ENNReal.ofReal |Ldot g a ρ Y'|) Y') =
      (fun Z => ENNReal.ofReal |∑ i, inner ℝ (dLvec g a ρ (configPos Z) i) (Z i).2| * Y (configPos Z)) := by
    funext Z
    by_cases h : 0 < Jval g (configPos Z)
    · have h' : 0 < Jlive g Z := h
      have hY1 : Y (configPos Z) = 1 :=
        Set.indicator_of_mem (show configPos Z ∈ {X : Fin N → Position g | 0 < Jval g X} from h) _
      rw [Set.indicator_of_mem (show Z ∈ {Y' : Config g N | 0 < Jlive g Y'} from h'), hY1, mul_one]
      rfl
    · have h' : ¬ 0 < Jlive g Z := h
      have hY0 : Y (configPos Z) = 0 :=
        Set.indicator_of_notMem (show configPos Z ∉ {X : Fin N → Position g | 0 < Jval g X} from h) _
      rw [Set.indicator_of_notMem (show Z ∉ {Y' : Config g N | 0 < Jlive g Y'} from h'), hY0, mul_zero]
  -- pointwise bound on the integrand
  have hpt : ∀ X : Fin N → Position g,
      Set.indicator {X : Fin N → Position g | ¬ TwoClosePairs g X}
        (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
          Real.sqrt (∑ i, ‖dLvec g a ρ X i‖^2)) * Y X) X
      ≤ ENNReal.ofReal 2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          Set.indicator {X : Fin N → Position g | pairDist g X i j < q N}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (q N / pairDist g X i j) *
              Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2))) X := by
    intro X
    by_cases hT : TwoClosePairs g X
    · rw [Set.indicator_of_notMem (show X ∉ {X : Fin N → Position g | ¬ TwoClosePairs g X} from fun h => h hT)]
      exact zero_le
    · rw [Set.indicator_of_mem (show X ∈ {X : Fin N → Position g | ¬ TwoClosePairs g X} from hT)]
      by_cases hJ : 0 < Jval g X
      · have hY1 : Y X = 1 := by
          rw [hYdef]; exact Set.indicator_of_mem (show X ∈ {X : Fin N → Position g | 0 < Jval g X} from hJ) _
        rw [hY1, mul_one]
        have hP0 : 0 ≤ Pfun g s β a ρ X * Real.sqrt (∑ i, ‖dLvec g a ρ X i‖^2) :=
          mul_nonneg (tail_Pfun_nonneg g s β a ρ X) (Real.sqrt_nonneg _)
        have hS := lj_S_le g hN1 X hT hJ
        have hite_nn : ∀ i j : Fin N, 0 ≤ (if pairDist g X i j < q N then
            Pfun g s β a ρ X * (q N / pairDist g X i j) * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2) else 0) := by
          intro i j
          split_ifs with h
          · exact mul_nonneg (mul_nonneg (tail_Pfun_nonneg g s β a ρ X)
              (div_nonneg (by unfold q; positivity) (pairDist_nonneg g X i j))) (Real.sqrt_nonneg _)
          · exact le_rfl
        have hsum : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
            (if pairDist g X i j < q N then
              Pfun g s β a ρ X * (q N / pairDist g X i j) * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2) else 0)
            = (Pfun g s β a ρ X * Real.sqrt (∑ i, ‖dLvec g a ρ X i‖^2)) *
              ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
                (if pairDist g X i j < q N then q N / pairDist g X i j else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        have hreal : Pfun g s β a ρ X * Sfun g X * Real.sqrt (∑ i, ‖dLvec g a ρ X i‖^2) ≤
            2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
              (if pairDist g X i j < q N then
                Pfun g s β a ρ X * (q N / pairDist g X i j) * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2) else 0) := by
          rw [hsum]
          have := mul_le_mul_of_nonneg_left hS hP0
          linarith [show Pfun g s β a ρ X * Sfun g X * Real.sqrt (∑ i, ‖dLvec g a ρ X i‖^2)
              = (Pfun g s β a ρ X * Real.sqrt (∑ i, ‖dLvec g a ρ X i‖^2)) * Sfun g X by ring]
        calc ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt (∑ i, ‖dLvec g a ρ X i‖^2))
            ≤ ENNReal.ofReal (2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
              (if pairDist g X i j < q N then
                Pfun g s β a ρ X * (q N / pairDist g X i j) * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2) else 0)) :=
              ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal 2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal
              (if pairDist g X i j < q N then
                Pfun g s β a ρ X * (q N / pairDist g X i j) * Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2) else 0) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
                (fun i _ => Finset.sum_nonneg fun j _ => hite_nn i j)]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hite_nn i j)]
          _ ≤ _ := by
              refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_))
              by_cases h : pairDist g X i j < q N
              · rw [if_pos h, Set.indicator_of_mem (show X ∈ {X : Fin N → Position g | pairDist g X i j < q N} from h)]
              · rw [if_neg h, Set.indicator_of_notMem (show X ∉ {X : Fin N → Position g | pairDist g X i j < q N} from h),
                  ENNReal.ofReal_zero]
      · have hY0 : Y X = 0 := by
          rw [hYdef]; exact Set.indicator_of_notMem (show X ∉ {X : Fin N → Position g | 0 < Jval g X} from hJ) _
        rw [hY0, mul_zero]
        exact zero_le
  -- integrate
  have hG := fun i j : Fin N => lj_G_meas g hg s β Cρ a hCρ ha ha' ρ hρ N i j
  have hint : ∫⁻ X, Set.indicator {X : Fin N → Position g | ¬ TwoClosePairs g X}
        (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
          Real.sqrt (∑ i, ‖dLvec g a ρ X i‖^2)) * Y X) X ∂(Measure.pi fun _ : Fin N => mu g ρ)
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Cc / N) := by
    refine le_trans (lintegral_mono hpt) ?_
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hG i j)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hG i j)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
      lintegral_finsetSum _ (fun j _ => hG i j))) ?_
    exact hc ρ hρ N (le_trans (le_max_right _ _) hN) hN2
  have hfinal : ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) * (ENNReal.ofReal 2 * ENNReal.ofReal (Cc / N))
      = ENNReal.ofReal (Cv * (2 * Cc) * Real.exp (β * (M + Kfun M A t)) / N) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg hCv.le (Real.exp_pos _).le)]
    congr 1
    ring
  refine le_trans (le_of_eq (congrArg (stoppedExpect g s β a ρ M A N t) hfun)) (le_trans hcl ?_)
  rw [← hfinal]
  exact mul_le_mul_of_nonneg_left hint (by positivity)


end ThermalChaos.StopProofs
