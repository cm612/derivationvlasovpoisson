module
public import ThermalChaos.Stop.Velocity.Assembly
public import ThermalChaos.Stop.Velocity.RelEnergy
public import ThermalChaos.Stop.Shared.MarkedPairAssembly
public import ThermalChaos.Stop.Shared.MarkPairBound
public import ThermalChaos.Stop.Shared.Ball
public import ThermalChaos.Stop.Shared.PairMeasurable
public import ThermalChaos.Stop.Transfer.Moments
public import ThermalChaos.Stop.WorkEst.LowEnergy
public import ThermalChaos.Stop.Definition
public import ThermalChaos.Infra.Flow

/-! Step A of the velocity-integration plan: `work_pointwise` (blueprint `StopProofs.lean`, WK, L545).
Helpers are prefixed `wk_`.  Route: `velocity_integration` (2) with `d = ±e_k`, the force bound
`relForce_bound`, `Sfun ≤ 1 + q/r_ij` off `TwoClosePairs`, and the mark-pair lemmas nested for the
three marks `X_i, X_j, X_l`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Mark-pair kernel `W1(x,y) = 1_{dist(x,y) ≤ 2q} (1 + q/dist(x,y))`. -/
noncomputable def wk_W1 (g : Geometry) (N : ℕ) (x y : Position g) : ℝ≥0∞ :=
  Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
    (fun y => ENNReal.ofReal (1 + q N / distance g x.val y.val)) y

/-- Mark-pair kernel `W2(x,y) = dist(x,y)^{-2}`. -/
noncomputable def wk_W2 (g : Geometry) (x y : Position g) : ℝ≥0∞ :=
  ENNReal.ofReal (distance g x.val y.val ^ (-2 : ℝ))

theorem wk_dist_meas (g : Geometry) :
    Measurable (fun z : Position g × Position g => distance g z.1.val z.2.val) := by
  have he : (fun z : Position g × Position g => distance g z.1.val z.2.val) =
      (fun z : Position g × Position g => distance g (z.1.val - z.2.val) 0) := by
    funext z; cases g <;> simp [distance]
  rw [he]
  exact (ballDistance_meas g).comp ((measurable_subtype_coe.comp measurable_fst).sub
    (measurable_subtype_coe.comp measurable_snd))

theorem wk_dist_fix_meas (g : Geometry) (x : Position g) :
    Measurable (fun y : Position g => distance g x.val y.val) :=
  by
  have he : (fun y : Position g => distance g x.val y.val) =
      (fun y : Position g => distance g (x.val - y.val) 0) := by
    funext y; cases g <;> simp [distance]
  rw [he]
  exact (ballDistance_meas g).comp (measurable_const.sub measurable_subtype_coe)

theorem wk_dist_nonneg (g : Geometry) (x y : Position g) : 0 ≤ distance g x.val y.val := by
  cases g <;> unfold distance <;> positivity

theorem wk_W1_meas (g : Geometry) (N : ℕ) : Measurable (Function.uncurry (wk_W1 g N)) := by
  have hd := wk_dist_meas g
  have hset : MeasurableSet {z : Position g × Position g | distance g z.1.val z.2.val ≤ 2 * q N} :=
    measurableSet_le hd measurable_const
  have hf : Measurable (fun z : Position g × Position g =>
      ENNReal.ofReal (1 + q N / distance g z.1.val z.2.val)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.div hd))
  have he : Function.uncurry (wk_W1 g N) = Set.indicator
      {z : Position g × Position g | distance g z.1.val z.2.val ≤ 2 * q N}
      (fun z => ENNReal.ofReal (1 + q N / distance g z.1.val z.2.val)) := by
    funext z
    simp only [Function.uncurry, wk_W1, Set.indicator_apply, Set.mem_setOf_eq]
  rw [he]
  exact hf.indicator hset

theorem wk_W2_meas (g : Geometry) : Measurable (Function.uncurry (wk_W2 g)) :=
  ENNReal.measurable_ofReal.comp ((wk_dist_meas g).pow_const _)

/-- Ball bound for `W1`: `∫ W1(x,y) dμ(y) ≤ C q³` for `N ≥ 4`. -/
theorem wk_W1_ball (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 4 ≤ N →
      ∀ x : Position g, ∫⁻ y, wk_W1 g N x y ∂mu g ρ ≤ ENNReal.ofReal (C * (q N)^3) := by
  obtain ⟨C0, hC0, hb0⟩ := ball_integral g hg Cρ hCρ 0 le_rfl (by norm_num)
  obtain ⟨C1, hC1, hb1⟩ := ball_integral g hg Cρ hCρ 1 zero_le_one (by norm_num)
  refine ⟨8 * C0 + 4 * C1, by linarith, fun ρ hρ N hN x => ?_⟩
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hN4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hq : 0 < q N := by unfold q; positivity
  have hq4 : q N ≤ 1/4 := by
    unfold q
    calc (N:ℝ)⁻¹ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hN4
      _ = 1/4 := by norm_num
  have hmeasS : MeasurableSet {y : Position g | distance g x.val y.val ≤ 2 * q N} :=
    measurableSet_le (wk_dist_fix_meas g x) measurable_const
  have hm0 : Measurable (Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
      (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ))))) :=
    (ENNReal.measurable_ofReal.comp ((wk_dist_fix_meas g x).pow_const _)).indicator hmeasS
  have hm1 : Measurable (Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
      (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(1:ℝ))))) :=
    (ENNReal.measurable_ofReal.comp ((wk_dist_fix_meas g x).pow_const _)).indicator hmeasS
  have hpt : ∀ y, wk_W1 g N x y ≤
      Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ)))) y +
      ENNReal.ofReal (q N) * Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(1:ℝ)))) y := by
    intro y
    unfold wk_W1
    by_cases h : distance g x.val y.val ≤ 2 * q N
    · have hd0 := wk_dist_nonneg g x y
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h, if_true, neg_zero, Real.rpow_zero,
        Real.rpow_neg_one]
      rw [← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_add zero_le_one
        (mul_nonneg hq.le (inv_nonneg.2 hd0))]
      apply ENNReal.ofReal_le_ofReal
      rw [div_eq_mul_inv]
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, if_false]
      exact bot_le
  have hsplit : ∫⁻ y, (Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ)))) y +
      ENNReal.ofReal (q N) * Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(1:ℝ)))) y) ∂mu g ρ =
      (∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ)))) y ∂mu g ρ) +
      ENNReal.ofReal (q N) * ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(1:ℝ)))) y ∂mu g ρ := by
    rw [lintegral_add_left hm0, lintegral_const_mul _ hm1]
  have hb0' := hb0 ρ hρ (2 * q N) (by linarith) (by linarith) x
  have hb1' := hb1 ρ hρ (2 * q N) (by linarith) (by linarith) x
  have e0 : C0 * (2 * q N) ^ ((3:ℝ) - 0) = 8 * C0 * (q N)^3 := by
    rw [show (3:ℝ) - 0 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  have e1 : C1 * (2 * q N) ^ ((3:ℝ) - 1) = 4 * C1 * (q N)^2 := by
    rw [show (3:ℝ) - 1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  calc ∫⁻ y, wk_W1 g N x y ∂mu g ρ
      ≤ ∫⁻ y, (Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ)))) y +
        ENNReal.ofReal (q N) * Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * q N}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(1:ℝ)))) y) ∂mu g ρ :=
        lintegral_mono hpt
    _ = _ := hsplit
    _ ≤ ENNReal.ofReal (C0 * (2 * q N) ^ ((3:ℝ) - 0)) +
          ENNReal.ofReal (q N) * ENNReal.ofReal (C1 * (2 * q N) ^ ((3:ℝ) - 1)) :=
        add_le_add hb0' (by gcongr)
    _ = ENNReal.ofReal ((8 * C0 + 4 * C1) * (q N)^3) := by
        rw [e0, e1, ← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_add
          (mul_nonneg (by linarith) (pow_nonneg hq.le 3))
          (mul_nonneg hq.le (mul_nonneg (by linarith) (pow_nonneg hq.le 2)))]
        congr 1
        ring

/-- Ball bound for `W2`: `∫ W2(x,y) dμ(y) ≤ B`, uniform in `x`. -/
theorem wk_W2_ball (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ x : Position g,
      ∫⁻ y, wk_W2 g x y ∂mu g ρ ≤ ENNReal.ofReal B := by
  obtain ⟨C2, hC2, hb2⟩ := ball_integral g hg Cρ hCρ 2 (by norm_num) (by norm_num)
  refine ⟨C2 * (1/2:ℝ)^((3:ℝ) - 2) + 4,
    add_pos_of_nonneg_of_pos (mul_nonneg hC2.le (Real.rpow_nonneg (by norm_num) _)) (by norm_num),
    fun ρ hρ x => ?_⟩
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hmeasS : MeasurableSet {y : Position g | distance g x.val y.val ≤ 1/2} :=
    measurableSet_le (wk_dist_fix_meas g x) measurable_const
  have hmT : Measurable (Set.indicator {y : Position g | distance g x.val y.val ≤ 1/2}
      (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(2:ℝ))))) :=
    (ENNReal.measurable_ofReal.comp ((wk_dist_fix_meas g x).pow_const _)).indicator hmeasS
  have hpt : ∀ y, wk_W2 g x y ≤ Set.indicator {y : Position g | distance g x.val y.val ≤ 1/2}
      (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(2:ℝ)))) y + ENNReal.ofReal 4 := by
    intro y
    unfold wk_W2
    by_cases h : distance g x.val y.val ≤ 1/2
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, if_true]
      exact le_add_of_nonneg_right (by positivity)
    · have hpos : 1/2 < distance g x.val y.val := lt_of_not_ge h
      have hd0 : 0 < distance g x.val y.val := by linarith
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h, if_false, zero_add]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_neg hd0.le, Real.rpow_two]
      have hsq : (1/4:ℝ) ≤ distance g x.val y.val ^ 2 := by nlinarith
      calc (distance g x.val y.val ^ 2)⁻¹ ≤ (1/4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
        _ = 4 := by norm_num
  have hint := lintegral_mono (μ := mu g ρ) hpt
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hint
  have hb2' := hb2 ρ hρ (1/2) (by norm_num) le_rfl x
  refine hint.trans ((add_le_add hb2' le_rfl).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (mul_nonneg hC2.le (Real.rpow_nonneg (by norm_num) _)) (by norm_num)]

/-- Row bound for `P` on `k` marks (from `RowEstimate`). -/
theorem wk_P_row (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β a Cρ : ℝ) (hβ : 0 < β)
    (hrow : RowEstimate g β Cρ a) (k : ℕ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N →
      ∀ (S : Finset (Fin N)) (u : Fin N → Position g), S.card = k →
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ S u ≤ ENNReal.ofReal C := by
  obtain ⟨ha, ha', hk, -⟩ := hrow
  obtain ⟨Ck, hCk, N₀, hb⟩ := hk k
  refine ⟨Ck, N₀, fun ρ hρ N hN S u hS => ?_⟩
  have hkN : k ≤ N := by
    rw [← hS]; simpa using Finset.card_le_univ S
  obtain ⟨hK, hEven⟩ := hKernel_meas_even g hg a ha ha' N
  exact marked_P_row g s β a Cρ hβ ρ hρ N S u hK hEven Ck
    (fun u' => hb ρ hρ N hN hkN u' (s.val * β) (sign_beta_bound s β hβ)) hS

/-- Pair bound (T1): `∫ P(X) W1(X_i,X_j) dμ^N ≤ C q³`. -/
theorem wk_pair_row (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β a Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ i j : Fin N, i ≠ j →
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j)
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * (q N)^3) := by
  obtain ⟨C2, N2, hr2⟩ := wk_P_row g hg s β a Cρ hβ hrow 2
  obtain ⟨CW, hCW, hw⟩ := wk_W1_ball g hg Cρ hCρ
  obtain ⟨ha, ha', -⟩ := hrow
  refine ⟨max C2 1 * CW, mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hCW, max N2 4,
    fun ρ hρ N hN hN4 i j hij => ?_⟩
  have hN2 : N2 ≤ N := le_trans (le_max_left _ _) hN
  have hN4' : 4 ≤ N := le_trans (le_max_right _ _) hN
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨x0⟩ := mo_nonempty g Cρ ρ hρ
  obtain ⟨hK, hEven⟩ := hKernel_meas_even g hg a ha ha' N
  have hpi : markLawOn g ρ (∅ : Finset (Fin N)) (fun _ => x0) =
      Measure.pi (fun _ : Fin N => mu g ρ) := by
    unfold markLawOn; simp
  have hcard : (insert j (insert i (∅ : Finset (Fin N)))).card = 2 := by
    simp [Finset.card_insert_of_notMem, hij.symm]
  have hrowP : ∀ y : Fin N → Position g,
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ (insert j (insert i (∅ : Finset (Fin N)))) y
        ≤ ENNReal.ofReal (max C2 1) :=
    fun y => (hr2 ρ hρ N hN2 _ y hcard).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have key := mark_pair_two_free g Cρ ρ hρ (fun X => ENNReal.ofReal (Pfun g s β a ρ X))
    (wk_W1 g N) (Pfun_meas_of g s β Cρ a ρ hρ N hK).ennreal_ofReal (wk_W1_meas g N)
    (ENNReal.ofReal (max C2 1)) (ENNReal.ofReal (CW * (q N)^3)) i j hij ∅ (fun _ => x0)
    (by simp) (by simp) hrowP (fun y => hw ρ hρ N hN4' y)
  rw [← hpi]
  refine key.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_right C2 1))]
  congr 1; ring

/-- Triple bound (T2): `∫ P(X) W2(X_x,X_l) W1(X_i,X_j) dμ^N ≤ C q³` for `x ∈ {i,j}`, `l ∉ {i,j}`. -/
theorem wk_triple (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β a Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ i j x l : Fin N, i ≠ j → (x = i ∨ x = j) → l ≠ i → l ≠ j →
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * wk_W2 g (X x) (X l) * wk_W1 g N (X i) (X j)
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * (q N)^3) := by
  obtain ⟨C3, N3, hr3⟩ := wk_P_row g hg s β a Cρ hβ hrow 3
  obtain ⟨B2, hB2, hw2⟩ := wk_W2_ball g hg Cρ hCρ
  obtain ⟨CW, hCW, hw1⟩ := wk_W1_ball g hg Cρ hCρ
  obtain ⟨ha, ha', -⟩ := hrow
  refine ⟨max C3 1 * B2 * CW, mul_pos (mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hB2) hCW,
    max N3 4, fun ρ hρ N hN hN4 i j x l hij hx hli hlj => ?_⟩
  have hN3 : N3 ≤ N := le_trans (le_max_left _ _) hN
  have hN4' : 4 ≤ N := le_trans (le_max_right _ _) hN
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨x0⟩ := mo_nonempty g Cρ ρ hρ
  obtain ⟨hK, hEven⟩ := hKernel_meas_even g hg a ha ha' N
  have hpi : markLawOn g ρ (∅ : Finset (Fin N)) (fun _ => x0) =
      Measure.pi (fun _ : Fin N => mu g ρ) := by
    unfold markLawOn; simp
  have hxl : x ≠ l := by
    rcases hx with h | h
    · rw [h]; exact hli.symm
    · rw [h]; exact hlj.symm
  have hxS : x ∈ (insert j (insert i (∅ : Finset (Fin N)))) := by
    rcases hx with h | h <;> simp [h]
  have hlS : l ∉ (insert j (insert i (∅ : Finset (Fin N)))) := by
    simp [hli, hlj]
  have hcardS : (insert j (insert i (∅ : Finset (Fin N)))).card = 2 := by
    simp [Finset.card_insert_of_notMem, hij.symm]
  have hcard3 : (insert l (insert j (insert i (∅ : Finset (Fin N))))).card = 3 := by
    rw [Finset.card_insert_of_notMem hlS, hcardS]
  have hPmeas : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X)) :=
    (Pfun_meas_of g s β Cρ a ρ hρ N hK).ennreal_ofReal
  have hrowP : ∀ y : Fin N → Position g,
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * wk_W2 g (X x) (X l)
        ∂markLawOn g ρ (insert j (insert i (∅ : Finset (Fin N)))) y
        ≤ ENNReal.ofReal (max C3 1) * ENNReal.ofReal B2 := by
    intro y
    have hrowl : ∀ z : Fin N → Position g,
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ (insert l (insert j (insert i (∅ : Finset (Fin N))))) z
          ≤ ENNReal.ofReal (max C3 1) :=
      fun z => (hr3 ρ hρ N hN3 _ z hcard3).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hball : ∀ z : Position g, ∫⁻ w, wk_W2 g z w ∂mu g ρ ≤ ENNReal.ofReal B2 :=
      fun z => hw2 ρ hρ z
    exact mark_pair_one_free g Cρ ρ hρ (fun X => ENNReal.ofReal (Pfun g s β a ρ X)) (wk_W2 g)
      hPmeas (wk_W2_meas g) (ENNReal.ofReal (max C3 1)) (ENNReal.ofReal B2) x l hxl
      (insert j (insert i (∅ : Finset (Fin N)))) y hxS hlS hrowl hball
  have hmP' : Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X) * wk_W2 g (X x) (X l)) :=
    hPmeas.mul (mo_meas_comp (wk_W2_meas g) x l)
  have key := mark_pair_two_free g Cρ ρ hρ
    (fun X => ENNReal.ofReal (Pfun g s β a ρ X) * wk_W2 g (X x) (X l)) (wk_W1 g N) hmP'
    (wk_W1_meas g N) (ENNReal.ofReal (max C3 1) * ENNReal.ofReal B2)
    (ENNReal.ofReal (CW * (q N)^3)) i j hij ∅ (fun _ => x0)
    (by simp) (by simp) hrowP (fun y => hw1 ρ hρ N hN4' y)
  rw [← hpi]
  refine key.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_right C3 1)),
    ← ENNReal.ofReal_mul (mul_nonneg (le_trans zero_le_one (le_max_right C3 1)) hB2.le)]
  congr 1; ring

/-! ### Direction vectors and the Sfun bound -/

/-- Direction `±e_k` at particles `i` and `j` (constant in the positions). -/
noncomputable def wk_dvec {N : ℕ} (i j : Fin N) (k : Fin 3) : Fin N → Pos :=
  fun m => (if m = i then EuclideanSpace.single k (1:ℝ) else 0) -
    (if m = j then EuclideanSpace.single k (1:ℝ) else 0)

theorem wk_norm_single (k : Fin 3) : ‖(EuclideanSpace.single k (1:ℝ) : Pos)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Pi.single_apply]

theorem wk_dvec_inner {N : ℕ} (i j : Fin N) (hij : i ≠ j) (k : Fin 3) (V : Fin N → Pos) :
    ∑ m, inner ℝ (wk_dvec i j k m) (V m) =
      inner ℝ (EuclideanSpace.single k (1:ℝ)) (V i) - inner ℝ (EuclideanSpace.single k (1:ℝ)) (V j) := by
  have h : ∀ m, inner ℝ (wk_dvec i j k m) (V m) =
      (if m = i then inner ℝ (EuclideanSpace.single k (1:ℝ)) (V m) else 0) -
        (if m = j then inner ℝ (EuclideanSpace.single k (1:ℝ)) (V m) else 0) := by
    intro m
    by_cases h1 : m = i <;> by_cases h2 : m = j
    · exact absurd (h1.symm.trans h2) hij
    · simp [wk_dvec, h1, h2, inner_sub_left, hij, hij.symm]
    · simp [wk_dvec, h1, h2, inner_sub_left, hij, hij.symm]
    · simp [wk_dvec, h1, h2, inner_sub_left, hij, hij.symm]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem wk_dvec_norm_sq {N : ℕ} (i j : Fin N) (hij : i ≠ j) (k : Fin 3) :
    ∑ m, ‖wk_dvec i j k m‖ ^ 2 = 2 := by
  have h : ∀ m, ‖wk_dvec i j k m‖ ^ 2 =
      (if m = i then (1:ℝ) else 0) + (if m = j then (1:ℝ) else 0) := by
    intro m
    by_cases h1 : m = i <;> by_cases h2 : m = j
    · exact absurd (h1.symm.trans h2) hij
    · simp [wk_dvec, h1, h2, wk_norm_single, hij, hij.symm]
    · simp [wk_dvec, h1, h2, wk_norm_single, hij, hij.symm]
    · simp [wk_dvec, h1, h2]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

theorem wk_dvec_sqrt {N : ℕ} (i j : Fin N) (hij : i ≠ j) (k : Fin 3) :
    Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2) ≤ 2 := by
  rw [wk_dvec_norm_sq i j hij k]
  calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `Sfun ≤ 1 + q/r_ij` when `r_ij ≤ 2q` and no two close pairs (all other pairs have `r > 2q`). -/
theorem wk_Sfun_le (g : Geometry) {N : ℕ} (hN : 2 ≤ N) (X : Fin N → Position g) (i j : Fin N)
    (hlt : i < j) (hX : ¬ TwoClosePairs g X) (hd : pairDist g X i j ≤ 2 * q N) :
    Sfun g X ≤ 1 + q N / pairDist g X i j := by
  have hq : 0 < q N := by
    unfold q
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    positivity
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hnn : 0 ≤ q N / pairDist g X i j := div_nonneg hq.le (lw_pairDist_nonneg g X i j)
  have hterm : ∀ a b : Fin N,
      (if a < b then q N / pairDist g X a b else 0) ≤ 1 + q N / pairDist g X i j := by
    intro a b
    split_ifs with hab
    · by_cases hpair : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := hpair
        linarith
      · have hfar : 2 * q N < pairDist g X a b := by
          by_contra hcon
          push_neg at hcon
          exact hX ⟨a, b, i, j, hab, hlt, not_and_or.1 hpair, hcon, hd⟩
        have hr : 0 < pairDist g X a b := by linarith
        have h12 : q N / pairDist g X a b ≤ 1/2 := by
          rw [div_le_iff₀ hr]
          linarith
        linarith
    · linarith
  unfold Sfun
  apply max_le
  · linarith
  · apply ciSup_le
    intro a
    apply ciSup_le
    intro b
    exact hterm a b

/-! ### The pointwise bound and the integral of one pair -/

/-- Velocity kernel of a pair: `Y_ij(X) = 1_{r_ij ≤ 2q} C_F (1 + q Σ_l (r_il^{-2} + r_jl^{-2}))`. -/
noncomputable def wk_Yp (g : Geometry) (CF : ℝ) {N : ℕ} (i j : Fin N) (X : Fin N → Position g) :
    ℝ≥0∞ :=
  if distance g (X i).val (X j).val ≤ 2 * q N then
    ENNReal.ofReal (CF * (1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
      (distance g (X i).val (X l).val ^ (-2:ℝ) + distance g (X j).val (X l).val ^ (-2:ℝ))))
  else 0

/-- The integrand bound: `G_ij = P W1_ij + Σ_l q (P W1_ij W2_il + P W1_ij W2_jl)`. -/
noncomputable def wk_G (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (i j : Fin N) (X : Fin N → Position g) : ℝ≥0∞ :=
  ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) +
    ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j), ENNReal.ofReal (q N) *
      (ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X i) (X l) +
       ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X j) (X l))

theorem wk_ofReal_expand {ι : Type*} (p w c : ℝ) (L : Finset ι) (a b : ι → ℝ)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hc : 0 ≤ c) (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) :
    ENNReal.ofReal (p * w * (1 + c * ∑ l ∈ L, (a l + b l))) =
      ENNReal.ofReal p * ENNReal.ofReal w + ∑ l ∈ L, ENNReal.ofReal c *
        (ENNReal.ofReal p * ENNReal.ofReal w * ENNReal.ofReal (a l) +
         ENNReal.ofReal p * ENNReal.ofReal w * ENNReal.ofReal (b l)) := by
  have hs : ∑ l ∈ L, c * (p * w * a l + p * w * b l) = p * w * (c * ∑ l ∈ L, (a l + b l)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hpw : 0 ≤ p * w := mul_nonneg hp hw
  have hsum_nn : 0 ≤ ∑ l ∈ L, c * (p * w * a l + p * w * b l) :=
    Finset.sum_nonneg (fun l _ => mul_nonneg hc (add_nonneg (mul_nonneg hpw (ha l)) (mul_nonneg hpw (hb l))))
  have h1 : p * w * (1 + c * ∑ l ∈ L, (a l + b l)) =
      p * w + ∑ l ∈ L, c * (p * w * a l + p * w * b l) := by
    rw [hs]; ring
  rw [h1, ENNReal.ofReal_add hpw hsum_nn, ENNReal.ofReal_sum_of_nonneg
    (fun l _ => mul_nonneg hc (add_nonneg (mul_nonneg hpw (ha l)) (mul_nonneg hpw (hb l))))]
  rw [ENNReal.ofReal_mul hp]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add (mul_nonneg hpw (ha l)) (mul_nonneg hpw (hb l)),
    ENNReal.ofReal_mul hpw, ENNReal.ofReal_mul hpw, ENNReal.ofReal_mul hp]

/-- Pointwise domination of the velocity integrand by `2 C_F G_ij`. -/
theorem wk_pointwise (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (hN : 2 ≤ N) (CF : ℝ) (hCF : 0 ≤ CF) (i j : Fin N) (hlt : i < j) (k : Fin 3)
    (X : Fin N → Position g) :
    Set.indicator {X : Fin N → Position g | ¬ TwoClosePairs g X}
      (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
        Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2)) * wk_Yp g CF i j X) X ≤
      ENNReal.ofReal (2 * CF) * wk_G g s β a ρ i j X := by
  by_cases hT : TwoClosePairs g X
  · rw [Set.indicator_of_notMem (show X ∉ {X : Fin N → Position g | ¬ TwoClosePairs g X} from
      fun h => h hT)]
    exact zero_le
  rw [Set.indicator_of_mem (show X ∈ {X : Fin N → Position g | ¬ TwoClosePairs g X} from hT)]
  by_cases hd : distance g (X i).val (X j).val ≤ 2 * q N
  · have hpd : pairDist g X i j ≤ 2 * q N := hd
    have hSle : Sfun g X ≤ 1 + q N / distance g (X i).val (X j).val :=
      wk_Sfun_le g hN X i j hlt hT hpd
    have hsq := wk_dvec_sqrt i j hlt.ne k
    have hq0 : 0 ≤ q N := by unfold q; positivity
    have hr0 : 0 ≤ distance g (X i).val (X j).val := wk_dist_nonneg g _ _
    have hw0 : 0 ≤ 1 + q N / distance g (X i).val (X j).val := by
      have := div_nonneg hq0 hr0; linarith
    have hp : 0 ≤ Pfun g s β a ρ X := by unfold Pfun; split_ifs <;> positivity
    have hS1 : 0 ≤ Sfun g X := le_trans zero_le_one (le_max_left _ _)
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
        (distance g (X i).val (X l).val ^ (-2:ℝ) + distance g (X j).val (X l).val ^ (-2:ℝ)) :=
      Finset.sum_nonneg (fun l _ => add_nonneg (Real.rpow_nonneg (wk_dist_nonneg g _ _) _)
        (Real.rpow_nonneg (wk_dist_nonneg g _ _) _))
    have hA0 : 0 ≤ 1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
        (distance g (X i).val (X l).val ^ (-2:ℝ) + distance g (X j).val (X l).val ^ (-2:ℝ)) := by
      have := mul_nonneg hq0 hsum_nn; linarith
    have hCF2 : 0 ≤ 2 * CF := by linarith
    have hG : wk_G g s β a ρ i j X = ENNReal.ofReal (Pfun g s β a ρ X *
        (1 + q N / distance g (X i).val (X j).val) *
        (1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
          (distance g (X i).val (X l).val ^ (-2:ℝ) + distance g (X j).val (X l).val ^ (-2:ℝ)))) := by
      have hW1 : wk_W1 g N (X i) (X j) =
          ENNReal.ofReal (1 + q N / distance g (X i).val (X j).val) := by
        unfold wk_W1
        rw [Set.indicator_of_mem
          (show X j ∈ {y : Position g | distance g (X i).val y.val ≤ 2 * q N} from hd)]
      have hexp := wk_ofReal_expand (Pfun g s β a ρ X) (1 + q N / distance g (X i).val (X j).val)
        (q N) (Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j))
        (fun l => distance g (X i).val (X l).val ^ (-2:ℝ))
        (fun l => distance g (X j).val (X l).val ^ (-2:ℝ)) hp hw0 hq0
        (fun l => Real.rpow_nonneg (wk_dist_nonneg g _ _) _)
        (fun l => Real.rpow_nonneg (wk_dist_nonneg g _ _) _)
      unfold wk_G
      rw [hW1, hexp]
      rfl
    rw [hG]
    unfold wk_Yp
    rw [if_pos hd]
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hp hS1) (Real.sqrt_nonneg _)),
      ← ENNReal.ofReal_mul hCF2]
    apply ENNReal.ofReal_le_ofReal
    have hSs : Sfun g X * Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2) ≤
        (1 + q N / distance g (X i).val (X j).val) * 2 :=
      mul_le_mul hSle hsq (Real.sqrt_nonneg _) hw0
    have h0 : 0 ≤ Pfun g s β a ρ X * CF * (1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
        (distance g (X i).val (X l).val ^ (-2:ℝ) + distance g (X j).val (X l).val ^ (-2:ℝ))) :=
      mul_nonneg (mul_nonneg hp hCF) hA0
    nlinarith [mul_le_mul_of_nonneg_left hSs h0]
  · unfold wk_Yp
    rw [if_neg hd, mul_zero]
    exact zero_le

/-- Integral of `G_ij` against the product law, from the mark-pair bounds. -/
theorem wk_G_int (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j)
    (hPm : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X)))
    (Ca Cb : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hA : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j)
      ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal Ca)
    (hBi : ∀ l : Fin N, l ≠ i → l ≠ j → ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) *
      wk_W1 g N (X i) (X j) * wk_W2 g (X i) (X l) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
        ENNReal.ofReal Cb)
    (hBj : ∀ l : Fin N, l ≠ i → l ≠ j → ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) *
      wk_W1 g N (X i) (X j) * wk_W2 g (X j) (X l) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
        ENNReal.ofReal Cb) :
    ∫⁻ X, wk_G g s β a ρ i j X ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
      ENNReal.ofReal Ca + ENNReal.ofReal (2 * Cb) := by
  have hN0 : (N:ℝ) ≠ 0 := (show (0:ℝ) < N by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith).ne'
  have hNq1 : (N:ℝ) * q N = 1 := by unfold q; field_simp
  have hNq : (N:ℝ≥0∞) * ENNReal.ofReal (q N) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), hNq1, ENNReal.ofReal_one]
  have hW1m : Measurable (fun X : Fin N → Position g => wk_W1 g N (X i) (X j)) :=
    mo_meas_comp (wk_W1_meas g N) i j
  have hM1 : Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j)) := hPm.mul hW1m
  have hf : ∀ l : Fin N, Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X i) (X l)) :=
    fun l => hM1.mul (mo_meas_comp (wk_W2_meas g) i l)
  have hfj : ∀ l : Fin N, Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X j) (X l)) :=
    fun l => hM1.mul (mo_meas_comp (wk_W2_meas g) j l)
  have hfl : ∀ l : Fin N, Measurable (fun X : Fin N → Position g => ENNReal.ofReal (q N) *
      (ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X i) (X l) +
       ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X j) (X l))) :=
    fun l => measurable_const.mul ((hf l).add (hfj l))
  have hsplit : ∫⁻ X, wk_G g s β a ρ i j X ∂(Measure.pi fun _ : Fin N => mu g ρ) =
      (∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j)
        ∂(Measure.pi fun _ : Fin N => mu g ρ)) +
      ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j), ∫⁻ X, ENNReal.ofReal (q N) *
        (ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X i) (X l) +
         ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X j) (X l))
        ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
    unfold wk_G
    rw [lintegral_add_left hM1, lintegral_finsetSum _ (fun l _ => hfl l)]
  rw [hsplit]
  have hterm : ∀ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
      ∫⁻ X, ENNReal.ofReal (q N) *
        (ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X i) (X l) +
         ENNReal.ofReal (Pfun g s β a ρ X) * wk_W1 g N (X i) (X j) * wk_W2 g (X j) (X l))
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
      ENNReal.ofReal (q N) * (ENNReal.ofReal Cb + ENNReal.ofReal Cb) := by
    intro l hl
    obtain ⟨hli, hlj⟩ := (Finset.mem_filter.1 hl).2
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hf l)]
    exact mul_le_mul_of_nonneg_left (add_le_add (hBi l hli hlj) (hBj l hli hlj)) (zero_le)
  have h2 : ENNReal.ofReal Cb + ENNReal.ofReal Cb = ENNReal.ofReal (2 * Cb) := by
    rw [← ENNReal.ofReal_add hCb hCb]; ring_nf
  have hsumL : ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
      ENNReal.ofReal (q N) * (ENNReal.ofReal Cb + ENNReal.ofReal Cb) ≤ ENNReal.ofReal (2 * Cb) := by
    calc ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
          ENNReal.ofReal (q N) * (ENNReal.ofReal Cb + ENNReal.ofReal Cb)
        ≤ ∑ _l : Fin N, ENNReal.ofReal (q N) * (ENNReal.ofReal Cb + ENNReal.ofReal Cb) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (N:ℝ≥0∞) * (ENNReal.ofReal (q N) * ENNReal.ofReal (2 * Cb)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2]
      _ = ENNReal.ofReal (2 * Cb) := by rw [← mul_assoc, hNq, one_mul]
  calc _ ≤ ENNReal.ofReal Ca + ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
          ENNReal.ofReal (q N) * (ENNReal.ofReal Cb + ENNReal.ofReal Cb) :=
        add_le_add hA (Finset.sum_le_sum hterm)
    _ ≤ ENNReal.ofReal Ca + ENNReal.ofReal (2 * Cb) := add_le_add le_rfl hsumL

/-- Per-pair integral: `∫ 1_{¬TwoClosePairs} (P Sfun √2) Y_ij ≤ C q³`. -/
theorem wk_pair_int (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β a Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (CF : ℝ) (hCF : 0 < CF) :
    ∃ CI : ℝ, 0 < CI ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ (i j : Fin N) (k : Fin 3), i < j →
        ∫⁻ X, Set.indicator {X : Fin N → Position g | ¬ TwoClosePairs g X}
          (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
            Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2)) * wk_Yp g CF i j X) X
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (CI * (q N)^3) := by
  obtain ⟨Ca, hCa, Na, hA⟩ := wk_pair_row g hg s β a Cρ hβ hCρ hrow
  obtain ⟨Cb, hCb, Nb, hB⟩ := wk_triple g hg s β a Cρ hβ hCρ hrow
  obtain ⟨ha, ha', -⟩ := hrow
  refine ⟨2 * CF * (Ca + 2 * Cb), mul_pos (mul_pos two_pos hCF) (by linarith), max Na Nb,
    fun ρ hρ N hN hN4 i j k hlt => ?_⟩
  have hN1 : Na ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : Nb ≤ N := le_trans (le_max_right _ _) hN
  have hij : i ≠ j := hlt.ne
  have hN2' : 2 ≤ N := by omega
  obtain ⟨hK, -⟩ := hKernel_meas_even g hg a ha ha' N
  have hPm : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X)) :=
    (Pfun_meas_of g s β Cρ a ρ hρ N hK).ennreal_ofReal
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hqq : 0 ≤ (q N)^3 := pow_nonneg hq0 3
  have hG := wk_G_int g s β a ρ hN2' i j hij hPm (Ca * (q N)^3) (Cb * (q N)^3)
    (mul_nonneg hCa.le hqq) (mul_nonneg hCb.le hqq)
    (hA ρ hρ N hN1 hN4 i j hij)
    (fun l hli hlj => by
      calc _ = ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * wk_W2 g (X i) (X l) *
            wk_W1 g N (X i) (X j) ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
          lintegral_congr (fun X => by ring)
        _ ≤ _ := hB ρ hρ N hN2 hN4 i j i l hij (Or.inl rfl) hli hlj)
    (fun l hli hlj => by
      calc _ = ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * wk_W2 g (X j) (X l) *
            wk_W1 g N (X i) (X j) ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
          lintegral_congr (fun X => by ring)
        _ ≤ _ := hB ρ hρ N hN2 hN4 i j j l hij (Or.inr rfl) hli hlj)
  calc _ ≤ ∫⁻ X, ENNReal.ofReal (2 * CF) * wk_G g s β a ρ i j X
          ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
        lintegral_mono (fun X => wk_pointwise g s β a ρ hN2' CF hCF.le i j hlt k X)
    _ = ENNReal.ofReal (2 * CF) * ∫⁻ X, wk_G g s β a ρ i j X
          ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * CF) * (ENNReal.ofReal (Ca * (q N)^3) +
          ENNReal.ofReal (2 * (Cb * (q N)^3))) :=
        mul_le_mul_of_nonneg_left hG (zero_le)
    _ = ENNReal.ofReal (2 * CF * (Ca + 2 * Cb) * (q N)^3) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hCa.le hqq)
          (mul_nonneg (by norm_num) (mul_nonneg hCb.le hqq)),
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

/-! ### Along the live flow -/

theorem wk_norm_le (w : Pos) :
    ‖w‖ ≤ ∑ k : Fin 3, |inner ℝ (EuclideanSpace.single k (1:ℝ)) w| := by
  have h : ∀ k : Fin 3, inner ℝ (EuclideanSpace.single k (1:ℝ)) w = w k := fun k => by
    simp [EuclideanSpace.inner_single_left]
  simp only [h, Fin.sum_univ_three]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (w 0), sq_abs (w 1), sq_abs (w 2), mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1)),
    mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 2)),
    mul_nonneg (abs_nonneg (w 1)) (abs_nonneg (w 2)), abs_nonneg (w 0), abs_nonneg (w 1),
    abs_nonneg (w 2)]

/-- Along the live flow, `ofReal t < τ` gives survival, no `TwoClosePairs`, and distances `> q²`. -/
theorem wk_flow_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (hN : 2 ≤ N) (A M : ℝ) (hA : 0 ≤ A) (Z : Config g N) (t : ℝ) (ht : 0 ≤ t)
    (hτ : ENNReal.ofReal t < stopTime g s a ρ M A Z) :
    survives g s t Z ∧ ¬ TwoClosePairs g (configPos (liveFlow g s t Z)) ∧
      ∀ i j : Fin N, i ≠ j → (q N)^2 < pairDist g (configPos (liveFlow g s t Z)) i j := by
  have hInit : InitGood g a ρ M Z := by
    by_contra hI
    unfold stopTime at hτ
    rw [if_neg hI] at hτ
    exact absurd hτ (not_lt.2 bot_le)
  have hsurv : survives g s t Z := by
    have hle := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA).1 M Z
    have hlt := lt_of_lt_of_le hτ hle
    unfold lifetime at hlt
    obtain ⟨r, hr, hlt'⟩ := lt_sSup_iff.1 hlt
    obtain ⟨S, rfl, γ, hγ⟩ := hr
    have hS : t < S := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).1 hlt'
    exact ⟨ht, S, hS, γ, hγ⟩
  have hnot : ¬ StopEvent g s a ρ M A t (liveFlow g s t Z) := by
    intro hE
    have hle : sInf {r : ENNReal | ∃ v : ℝ, 0 ≤ v ∧ r = ENNReal.ofReal v ∧ survives g s v Z ∧
        StopEvent g s a ρ M A v (liveFlow g s v Z)} ≤ ENNReal.ofReal t :=
      sInf_le ⟨t, ht, rfl, hsurv, hE⟩
    have h2 : stopTime g s a ρ M A Z ≤ ENNReal.ofReal t := by
      unfold stopTime
      rw [if_pos hInit]
      exact hle
    exact absurd hτ (not_lt.2 h2)
  refine ⟨hsurv, fun h => hnot (Or.inr (Or.inr (Or.inl h))), fun i j hij => ?_⟩
  by_contra hcon
  push_neg at hcon
  exact hnot (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, hcon⟩))))

/-- The lifted live configuration is distinct when all pair distances are positive. -/
theorem wk_distinct_flow (g : Geometry) (s : Sign) {N : ℕ} (t : ℝ) (Z : Config g N)
    (hpos : ∀ i j : Fin N, i ≠ j → 0 < pairDist g (configPos (liveFlow g s t Z)) i j) :
    distinct g (liveLift g s t Z) := by
  intro i j hij hsing
  have h0 : distance g ((liveLift g s t Z i).1) ((liveLift g s t Z j).1) = 0 := by
    have hz := (EquilibriumProofs.ef_dist_zero_iff g _).2 hsing
    have he : distance g ((liveLift g s t Z i).1) ((liveLift g s t Z j).1) =
        distance g ((liveLift g s t Z i).1 - (liveLift g s t Z j).1) 0 := by
      cases g <;> simp [distance]
    rw [he, hz]
  have hp := hpos i j hij
  rw [pairDist_liveFlow_eq] at hp
  linarith

theorem wk_Yp_meas (g : Geometry) (CF : ℝ) (N : ℕ) (i j : Fin N) :
    Measurable (fun X : Fin N → Position g => wk_Yp g CF i j X) := by
  have hd : ∀ a b : Fin N, Measurable (fun X : Fin N → Position g => distance g (X a).val (X b).val) := by
    intro a b
    have he : (fun X : Fin N → Position g => distance g (X a).val (X b).val) =
        fun X => distance g ((X a).val - (X b).val) 0 := by
      funext X; cases g <;> simp [distance]
    rw [he]
    exact (ballDistance_meas g).comp ((measurable_subtype_coe.comp (measurable_pi_apply a)).sub
      (measurable_subtype_coe.comp (measurable_pi_apply b)))
  have hpow : ∀ a b : Fin N, Measurable (fun X : Fin N → Position g =>
      distance g (X a).val (X b).val ^ (-2:ℝ)) := fun a b => (hd a b).pow_const _
  have hsum : Measurable (fun X : Fin N → Position g => ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
      (distance g (X i).val (X l).val ^ (-2:ℝ) + distance g (X j).val (X l).val ^ (-2:ℝ))) :=
    Finset.measurable_sum _ (fun l _ => (hpow i l).add (hpow j l))
  have hreal : Measurable (fun X : Fin N → Position g => CF *
      (1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
        (distance g (X i).val (X l).val ^ (-2:ℝ) + distance g (X j).val (X l).val ^ (-2:ℝ)))) :=
    measurable_const.mul (measurable_const.add (measurable_const.mul hsum))
  exact Measurable.ite (measurableSet_le (hd i j) measurable_const)
    (ENNReal.measurable_ofReal.comp hreal) measurable_const

/-- Sum of stopped expectations: `E_{M,t}` is additive over finite sums (measurable summands). -/
theorem wk_se_sum (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β a : ℝ) (Cρ : ℝ)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (hN : 2 ≤ N) (M A : ℝ) (hA : 0 ≤ A) (t : ℝ) {ι : Type*} [Fintype ι]
    (F : ι → Config g N → ℝ≥0∞) (hF : ∀ p, Measurable (F p)) :
    stoppedExpect g s β a ρ M A N t (fun W => ∑ p, F p W) ≤
      ∑ p, stoppedExpect g s β a ρ M A N t (F p) := by
  have hflow : Measurable (fun Z : Config g N => liveFlow g s t Z) :=
    (flow_measurable g hg s N hN).2.1.comp (measurable_const.prodMk measurable_id)
  have hset : MeasurableSet {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} :=
    measurableSet_lt measurable_const
      ((stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA).2.2.2.1 M)
  have hmeasF : ∀ p, Measurable (fun Z : Config g N =>
      Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
        (fun Z => F p (liveFlow g s t Z)) Z) :=
    fun p => ((hF p).comp hflow).indicator hset
  unfold stoppedExpect
  calc ∫⁻ Z, Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
        (fun Z => ∑ p, F p (liveFlow g s t Z)) Z ∂initialLaw g β ρ N
      = ∫⁻ Z, ∑ p, Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
          (fun Z => F p (liveFlow g s t Z)) Z ∂initialLaw g β ρ N :=
        lintegral_congr (fun Z => by
          simp only [Set.indicator_apply]
          split_ifs <;> simp)
    _ = ∑ p, ∫⁻ Z, Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
          (fun Z => F p (liveFlow g s t Z)) Z ∂initialLaw g β ρ N :=
        lintegral_finsetSum _ (fun p _ => hmeasF p)
    _ ≤ _ := le_rfl

/-- Summand of the pointwise bound along the flow, indexed by `(i, (j, k))` with `i < j`. -/
noncomputable def wk_Psi (g : Geometry) (CF : ℝ) {N : ℕ} (p : Fin N × Fin N × Fin 3)
    (W : Config g N) : ℝ≥0∞ :=
  if p.1 < p.2.1 then
    ENNReal.ofReal |∑ m, inner ℝ (wk_dvec p.1 p.2.1 p.2.2 m) (W m).2| *
      wk_Yp g CF p.1 p.2.1 (configPos W)
  else 0

theorem wk_Psi_meas (g : Geometry) (CF : ℝ) (N : ℕ) (p : Fin N × Fin N × Fin 3) :
    Measurable (wk_Psi g CF p) := by
  by_cases h : p.1 < p.2.1
  · have hfun : wk_Psi g CF p = fun W : Config g N =>
        ENNReal.ofReal |∑ m, inner ℝ (wk_dvec p.1 p.2.1 p.2.2 m) (W m).2| *
          wk_Yp g CF p.1 p.2.1 (configPos W) := by
      funext W; simp only [wk_Psi, if_pos h]
    rw [hfun]
    refine Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (Finset.measurable_sum _ (fun m _ => measurable_const.inner (pmz_cfg_vel g m))))
    · exact (wk_Yp_meas g CF N p.1 p.2.1).comp (pmz_configPos g N)
  · have hfun : wk_Psi g CF p = fun _ => 0 := by
      funext W; simp only [wk_Psi, if_neg h]
    rw [hfun]
    exact measurable_const

theorem wk_sum_eq (g : Geometry) (CF : ℝ) (N : ℕ) (W : Config g N) :
    ∑ p : Fin N × Fin N × Fin 3, wk_Psi g CF p W =
      ∑ i, ∑ j, ∑ k : Fin 3, (if i < j then
        ENNReal.ofReal |∑ m, inner ℝ (wk_dvec i j k m) (W m).2| * wk_Yp g CF i j (configPos W)
        else 0) := by
  simp only [Fintype.sum_prod_type, wk_Psi]

theorem wk_dist_nonneg_pos (g : Geometry) (x y : Pos) : 0 ≤ distance g x y := by
  cases g <;> unfold distance <;> positivity

/-- Splitting a real bound `F ≤ (∑_k |v k|) K` into ENNReal summands. -/
theorem wk_split (v : Fin 3 → ℝ) (K F : ℝ) (hK : 0 ≤ K) (hF : F ≤ (∑ k, |v k|) * K) :
    ENNReal.ofReal F ≤ ∑ k, ENNReal.ofReal |v k| * ENNReal.ofReal K := by
  calc ENNReal.ofReal F ≤ ENNReal.ofReal ((∑ k, |v k|) * K) := ENNReal.ofReal_le_ofReal hF
    _ = ∑ k, ENNReal.ofReal (|v k| * K) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (abs_nonneg _) hK)]
    _ = _ := Finset.sum_congr rfl (fun k _ => ENNReal.ofReal_mul (abs_nonneg _))

theorem wk_Ioi_sum {N : ℕ} (i : Fin N) (F : Fin N → ℝ≥0∞) :
    ∑ j ∈ Finset.Ioi i, F j = ∑ j, if i < j then F j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- Pointwise bound along the live flow (`workDensity` by the `±e_k` decomposition). -/
theorem wk_flow_bound (g : Geometry) (s : Sign) {N : ℕ} (hg : ValidGeometry g) (hN : 2 ≤ N)
    (CF : ℝ) (hCF : 0 < CF)
    (hRF : ∀ Y : LiftConfig N, distinct g Y → ∀ i j : Fin N, i ≠ j →
      distance g (Y i).1 (Y j).1 ≤ 2 * q N →
      ‖relForce g s Y i j‖ ≤ CF * (1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
        (distance g (Y i).1 (Y l).1 ^ (-2:ℝ) + distance g (Y j).1 (Y l).1 ^ (-2:ℝ))))
    (Z : Config g N) (t : ℝ)
    (hpos : ∀ i j : Fin N, i ≠ j → (q N)^2 < pairDist g (configPos (liveFlow g s t Z)) i j) :
    workDensity g s (liveFlow g s t Z) ≤
      ∑ p : Fin N × Fin N × Fin 3, wk_Psi g CF p (liveFlow g s t Z) := by
  rw [wk_sum_eq]
  have hq : 0 < q N := by
    unfold q
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hpos0 : ∀ i j : Fin N, i ≠ j → 0 < pairDist g (configPos (liveFlow g s t Z)) i j :=
    fun i j h => lt_of_le_of_lt (pow_nonneg hq.le 2) (hpos i j h)
  have hdist := wk_distinct_flow g s t Z hpos0
  have hconv : ∀ a b : Fin N, distance g (configPos (liveFlow g s t Z) a).val
      (configPos (liveFlow g s t Z) b).val = distance g (liveLift g s t Z a).1 (liveLift g s t Z b).1 :=
    fun a b => pairDist_liveFlow_eq g s t Z a b
  have pair_bound : ∀ i j : Fin N,
      (if i < j then (if pairDist g (configPos (liveFlow g s t Z)) i j ≤ 2 * q N then
        ENNReal.ofReal (‖(liveFlow g s t Z i).2 - (liveFlow g s t Z j).2‖ *
          ‖relForce g s (fun l => lift g (liveFlow g s t Z l)) i j‖) else 0) else 0) ≤
      ∑ k : Fin 3, (if i < j then
        ENNReal.ofReal |∑ m, inner ℝ (wk_dvec i j k m) (liveFlow g s t Z m).2| *
          wk_Yp g CF i j (configPos (liveFlow g s t Z)) else 0) := by
    intro i j
    by_cases hlt : i < j
    · simp only [if_pos hlt]
      by_cases hd : pairDist g (configPos (liveFlow g s t Z)) i j ≤ 2 * q N
      · rw [if_pos hd]
        have hdd : distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 ≤ 2 * q N := by
          rw [← pairDist_liveFlow_eq]; exact hd
        have hFeq : relForce g s (fun l => lift g (liveFlow g s t Z l)) i j =
            relForce g s (liveLift g s t Z) i j := lw_relForce_wrap g s (liveLift g s t Z) i j
        rw [hFeq]
        have hFb := hRF (liveLift g s t Z) hdist i j hlt.ne hdd
        have hsumnn : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
            (distance g (liveLift g s t Z i).1 (liveLift g s t Z l).1 ^ (-2:ℝ) +
             distance g (liveLift g s t Z j).1 (liveLift g s t Z l).1 ^ (-2:ℝ)) :=
          Finset.sum_nonneg (fun l _ => add_nonneg
            (Real.rpow_nonneg (wk_dist_nonneg_pos g _ _) _)
            (Real.rpow_nonneg (wk_dist_nonneg_pos g _ _) _))
        have hKnn : 0 ≤ CF * (1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
            (distance g (liveLift g s t Z i).1 (liveLift g s t Z l).1 ^ (-2:ℝ) +
             distance g (liveLift g s t Z j).1 (liveLift g s t Z l).1 ^ (-2:ℝ))) :=
          mul_nonneg hCF.le (by have := mul_nonneg hq.le hsumnn; linarith)
        have hYp : wk_Yp g CF i j (configPos (liveFlow g s t Z)) = ENNReal.ofReal (CF *
            (1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
              (distance g (liveLift g s t Z i).1 (liveLift g s t Z l).1 ^ (-2:ℝ) +
               distance g (liveLift g s t Z j).1 (liveLift g s t Z l).1 ^ (-2:ℝ)))) := by
          unfold wk_Yp
          rw [if_pos (show distance g (configPos (liveFlow g s t Z) i).val
            (configPos (liveFlow g s t Z) j).val ≤ 2 * q N from hd)]
          simp only [hconv]
        have hw := wk_norm_le ((liveFlow g s t Z i).2 - (liveFlow g s t Z j).2)
        have hF : ‖(liveFlow g s t Z i).2 - (liveFlow g s t Z j).2‖ *
              ‖relForce g s (liveLift g s t Z) i j‖ ≤
            (∑ k : Fin 3, |inner ℝ (EuclideanSpace.single k (1:ℝ))
                ((liveFlow g s t Z i).2 - (liveFlow g s t Z j).2)|) * (CF * (1 + q N *
              ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
                (distance g (liveLift g s t Z i).1 (liveLift g s t Z l).1 ^ (-2:ℝ) +
                 distance g (liveLift g s t Z j).1 (liveLift g s t Z l).1 ^ (-2:ℝ)))) :=
          mul_le_mul hw hFb (norm_nonneg _) (Finset.sum_nonneg (fun k _ => abs_nonneg _))
        have key := wk_split (fun k => inner ℝ (EuclideanSpace.single k (1:ℝ))
            ((liveFlow g s t Z i).2 - (liveFlow g s t Z j).2)) _ _ hKnn hF
        rw [hYp]
        refine le_trans key (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_)))
        rw [wk_dvec_inner i j hlt.ne k (fun m => (liveFlow g s t Z m).2), inner_sub_right]
      · rw [if_neg hd]
        exact zero_le
    · simp [hlt]
  unfold workDensity
  exact Finset.sum_le_sum (fun i _ => by
    rw [wk_Ioi_sum]
    exact Finset.sum_le_sum (fun j _ => pair_bound i j))

/-- Pointwise work bound (blueprint `work_pointwise`). -/
theorem work_pointwise_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (workDensity g s) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^2 * (q N)^3) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨Cv, hCv, hv⟩ := velocity_integration_proof g hg s β Cρ hβ hCρ
  obtain ⟨Nv, hvN⟩ := hv a ha ha'
  obtain ⟨CF, hCF, Nr, hRF⟩ := relForce_bound_proof g hg s
  obtain ⟨CI, hCI, Nw, hW⟩ := wk_pair_int g hg s β a Cρ hβ hCρ hrow CF hCF
  refine ⟨3 * Cv * CI, mul_pos (mul_pos (by norm_num) hCv) hCI,
    max (max Nv Nr) (max Nw 4), fun ρ hρ N hN hN2 M A hM hA t ht => ?_⟩
  have hNv : Nv ≤ N := by omega
  have hNr : Nr ≤ N := by omega
  have hNw : Nw ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hdens : probabilityDensity g Cρ ρ := hρ.density
  have hmono : stoppedExpect g s β a ρ M A N t (workDensity g s) ≤
      stoppedExpect g s β a ρ M A N t (fun W => ∑ p : Fin N × Fin N × Fin 3, wk_Psi g CF p W) := by
    unfold stoppedExpect
    refine lintegral_mono (fun Z => ?_)
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    split_ifs with hτ
    · obtain ⟨-, -, hpos⟩ := wk_flow_facts g hg s Cρ a hCρ ha ha' ρ hdens N (by omega) A M hA Z t ht hτ
      exact wk_flow_bound g s hg (by omega) CF hCF
        (fun Y hY i j hij hd => hRF N hNr (by omega) Y hY i j hij hd) Z t
        (fun i j hij => hpos i j hij)
    · exact le_rfl
  have hc : ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) *
      ENNReal.ofReal (CI * (q N)^3) =
      ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t)) * (CI * (q N)^3)) :=
    (ENNReal.ofReal_mul (mul_nonneg hCv.le (Real.exp_pos _).le)).symm
  have hterm : ∀ p : Fin N × Fin N × Fin 3, stoppedExpect g s β a ρ M A N t (wk_Psi g CF p) ≤
      ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) * ENNReal.ofReal (CI * (q N)^3) := by
    rintro ⟨i, j, k⟩
    by_cases hlt : i < j
    · have hfun : wk_Psi g CF (i, j, k) = fun W : Config g N =>
          ENNReal.ofReal (|∑ m, inner ℝ ((fun _ : Fin N → Position g => wk_dvec i j k) (configPos W) m)
            (W m).2|) * (wk_Yp g CF i j) (configPos W) := by
        funext W
        simp only [wk_Psi, if_pos hlt]
      rw [hfun]
      refine le_trans ((hvN ρ hρ N hNv (by omega) M A hM hA t ht).2 (wk_Yp g CF i j)
        (fun _ => wk_dvec i j k) (wk_Yp_meas g CF N i j) measurable_const) ?_
      exact mul_le_mul_of_nonneg_left (hW ρ hdens N hNw hN4 i j k hlt) zero_le
    · have hfun : wk_Psi g CF (i, j, k) = fun _ => 0 := funext fun W => by
        simp only [wk_Psi, if_neg hlt]
      rw [hfun]
      unfold stoppedExpect
      simp
  calc stoppedExpect g s β a ρ M A N t (workDensity g s)
      ≤ _ := hmono
    _ ≤ ∑ p : Fin N × Fin N × Fin 3, stoppedExpect g s β a ρ M A N t (wk_Psi g CF p) :=
        le_trans (le_of_eq rfl)
          (wk_se_sum g hg s β a Cρ hCρ ha ha' ρ hdens N (by omega) M A hA t
            (fun p => wk_Psi g CF p) (fun p => wk_Psi_meas g CF N p))
    _ ≤ ∑ p : Fin N × Fin N × Fin 3, ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) *
          ENNReal.ofReal (CI * (q N)^3) := Finset.sum_le_sum (fun p _ => hterm p)
    _ = ENNReal.ofReal (3 * Cv * CI * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^2 * (q N)^3) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_prod, Fintype.card_fin]
        rw [nsmul_eq_mul, hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring

end ThermalChaos.StopProofs
