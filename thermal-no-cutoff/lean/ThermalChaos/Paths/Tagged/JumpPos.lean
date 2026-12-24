module
public import ThermalChaos.Stop.Flux.TwoPairsPoint
public import ThermalChaos.Stop.WorkEst.Pointwise
public import ThermalChaos.Stop.Smooth.Jump
public import ThermalChaos.Stop.Shared.MarkPair
public import ThermalChaos.Stop.Shared.Ball
public import ThermalChaos.Stop.Velocity.Assembly
public import ThermalChaos.Stop.Transfer.Moments
public import ThermalChaos.Paths.Defs
public import ThermalChaos.Partition.Kernel.Potential
public import ThermalChaos.Paths.Transfer.Fluct

/-! Step (b) of `tagged_transfer`: the `J > 0` part.  Pair weights `tj_E` (encounter, `r ≤ 2b`),
`tj_S` (`q/r` below `q`), the pair integral bound from `tpp_two`/`tpp_pair_step`. Helpers `tj_`. -/

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos StopProofs MeasureTheory Set
open scoped ENNReal

noncomputable def tj_E (g : Geometry) (b : ℝ) (x y : Position g) : ℝ≥0∞ :=
  if distance g x.val y.val ≤ 2 * b then 1 else 0

noncomputable def tj_S (g : Geometry) (N : ℕ) (x y : Position g) : ℝ≥0∞ :=
  if distance g x.val y.val < q N then ENNReal.ofReal (q N / distance g x.val y.val) else 0

noncomputable def tj_Y (g : Geometry) (N : ℕ) (b : ℝ) (i j : Fin N) (X : Fin N → Position g) :
    ℝ≥0∞ :=
  (if pairDist g X i j ≤ 2 * b then ENNReal.ofReal (((N:ℝ) * b)⁻¹) else 0) *
    (if 0 < Jval g X then 1 else 0)

theorem tj_E_symm (g : Geometry) (b : ℝ) (x y : Position g) : tj_E g b x y = tj_E g b y x := by
  unfold tj_E
  rw [show distance g y.val x.val = distance g x.val y.val from GreenProofs.gf_symm g y.val x.val]

theorem tj_S_symm (g : Geometry) (N : ℕ) (x y : Position g) : tj_S g N x y = tj_S g N y x := by
  unfold tj_S
  rw [show distance g y.val x.val = distance g x.val y.val from GreenProofs.gf_symm g y.val x.val]

theorem tj_E_meas (g : Geometry) (b : ℝ) : Measurable (Function.uncurry (tj_E g b)) := by
  have h : Measurable (fun z : Position g × Position g => distance g z.1.val z.2.val) :=
    wk_dist_meas g
  show Measurable (fun z : Position g × Position g =>
    if distance g z.1.val z.2.val ≤ 2 * b then (1:ℝ≥0∞) else 0)
  exact Measurable.ite (measurableSet_le h measurable_const) measurable_const measurable_const

theorem tj_S_meas (g : Geometry) (N : ℕ) : Measurable (Function.uncurry (tj_S g N)) := by
  have h : Measurable (fun z : Position g × Position g => distance g z.1.val z.2.val) :=
    wk_dist_meas g
  show Measurable (fun z : Position g × Position g =>
    if distance g z.1.val z.2.val < q N then
      ENNReal.ofReal (q N / distance g z.1.val z.2.val) else 0)
  exact Measurable.ite (measurableSet_lt h measurable_const)
    (ENNReal.measurable_ofReal.comp (measurable_const.div h)) measurable_const

theorem tj_Jval_meas (g : Geometry) (N : ℕ) : Measurable (fun X : Fin N → Position g => Jval g X) := by
  unfold Jval
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  exact (PartitionProofs.jKernel_measurable g N).comp
    ((measurable_subtype_coe.comp (measurable_pi_apply i)).sub
      (measurable_subtype_coe.comp (measurable_pi_apply j)))

theorem tj_Y_meas (g : Geometry) (N : ℕ) (b : ℝ) (i j : Fin N) :
    Measurable (tj_Y g N b i j) := by
  have he : (fun X : Fin N → Position g => pairDist g X i j) =
      fun X => distance g ((X i).val - (X j).val) 0 := by
    funext X; cases g <;> simp [pairDist, distance]
  have hd : Measurable (fun X : Fin N → Position g => pairDist g X i j) := by
    rw [he]
    exact (ballDistance_meas g).comp ((measurable_subtype_coe.comp (measurable_pi_apply i)).sub
      (measurable_subtype_coe.comp (measurable_pi_apply j)))
  unfold tj_Y
  exact Measurable.mul
    (Measurable.ite (measurableSet_le hd measurable_const)
      (ENNReal.measurable_ofReal.comp measurable_const) measurable_const)
    (Measurable.ite (measurableSet_lt measurable_const (tj_Jval_meas g N)) measurable_const
      measurable_const)

/-- Ball bound for the encounter weight. -/
theorem tj_E_ball (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ b : ℝ, 0 < b → b ≤ 1/4 →
      ∀ x : Position g, ∫⁻ y, tj_E g b x y ∂mu g ρ ≤ ENNReal.ofReal (C * b ^ 3) := by
  obtain ⟨C, hC, hball⟩ := ball_integral g hg Cρ hCρ 0 le_rfl (by norm_num)
  refine ⟨8 * C, by positivity, fun ρ hρ b hb hb4 x => ?_⟩
  have h := hball ρ hρ (2 * b) (by linarith) (by linarith) x
  have hfun : (fun y => tj_E g b x y) = Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ)))) := by
    funext y
    unfold tj_E Set.indicator
    simp
  rw [hfun]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (3:ℝ) - 0 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  apply le_of_eq
  ring

/-- Ball bound for the `q/r` weight. -/
theorem tj_S_ball (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ x : Position g, ∫⁻ y, tj_S g N x y ∂mu g ρ ≤ ENNReal.ofReal (C * (q N) ^ 3) := by
  obtain ⟨C, hC, hball⟩ := ball_integral g hg Cρ hCρ 1 zero_le_one (by norm_num)
  refine ⟨C, hC, fun ρ hρ N hN x => ?_⟩
  have h2N : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : 0 < q N := by unfold q; positivity
  have hq2 : q N ≤ 1/2 := by
    unfold q
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hpt : ∀ y, tj_S g N x y ≤ ENNReal.ofReal (q N) *
      Set.indicator {y : Position g | distance g x.val y.val ≤ q N}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(1:ℝ)))) y := by
    intro y
    simp only [tj_S, Set.indicator_apply, Set.mem_setOf_eq]
    by_cases h : distance g x.val y.val < q N
    · have hle : distance g x.val y.val ≤ q N := h.le
      rw [if_pos h, if_pos hle]
      refine le_of_eq ?_
      rw [Real.rpow_neg_one, div_eq_mul_inv, ENNReal.ofReal_mul hq0.le]
    · rw [if_neg h]
      exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (hball ρ hρ (q N) hq0 hq2 x) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul hq0.le]
  congr 1
  rw [show (3:ℝ) - 1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- Ball bound for the product of the two weights (same pair). -/
theorem tj_ES_ball (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ b : ℝ, 0 < b → b ≤ 1/4 → ∀ x : Position g,
        ∫⁻ y, tj_E g b x y * tj_S g N x y ∂mu g ρ ≤ ENNReal.ofReal (C * q N * b ^ 2) := by
  obtain ⟨C, hC, hball⟩ := ball_integral g hg Cρ hCρ 1 zero_le_one (by norm_num)
  refine ⟨4 * C, by positivity, fun ρ hρ N hN b hb hb4 x => ?_⟩
  have h2N : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : 0 < q N := by unfold q; positivity
  have hpt : ∀ y, tj_E g b x y * tj_S g N x y ≤ ENNReal.ofReal (q N) *
      Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
        (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(1:ℝ)))) y := by
    intro y
    simp only [tj_E, tj_S, Set.indicator_apply, Set.mem_setOf_eq]
    by_cases h2 : distance g x.val y.val ≤ 2 * b <;>
      by_cases h : distance g x.val y.val < q N <;>
      simp [h2, h, Real.rpow_neg_one, div_eq_mul_inv, ENNReal.ofReal_mul hq0.le]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hq2 : 2 * b ≤ 1/2 := by linarith
  refine (mul_le_mul_of_nonneg_left (hball ρ hρ (2 * b) (by linarith) hq2 x) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul hq0.le]
  congr 1
  rw [show (3:ℝ) - 1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  ring

theorem tj_markLaw_empty (g : Geometry) (ρ : Position g → ℝ) {N : ℕ} (u : Fin N → Position g) :
    markLawOn g ρ (∅ : Finset (Fin N)) u = Measure.pi (fun _ : Fin N => mu g ρ) := by
  unfold markLawOn; simp

theorem tj_count1 {N : ℕ} (i j : Fin N) :
    ∑ k : Fin N, ∑ l : Fin N, (if k = i ∧ l = j then (1:ℝ≥0∞) else 0) = 1 := by
  simp [ite_and, Finset.sum_ite_eq']

theorem tj_count2 {N : ℕ} (i j : Fin N) :
    ∑ k : Fin N, ∑ l : Fin N, (if k = j ∧ l = i then (1:ℝ≥0∞) else 0) = 1 := by
  simp [ite_and, Finset.sum_ite_eq']

/-- Pair sum: for a fixed ordered pair `i ≠ j`, the sum over unordered pairs `k < l` of the
`P`-weighted `q/r` and encounter weights is `≤ C (q b² + N² q³ b³)`. -/
theorem tj_pair_sum (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ D : ℝ, 0 < D ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : ℝ, 0 < b → b ≤ 1/4 → ∀ i j : Fin N, i ≠ j →
        ∑ k : Fin N, ∑ l ∈ Finset.Ioi k,
          ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k) (X l) * tj_E g b (X i) (X j)
            ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
        ENNReal.ofReal (D * (q N * b ^ 2 + (N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3)) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨R, hR, N₀, hRN⟩ := tpp_row g hg s β Cρ a hβ hCρ hrow
  obtain ⟨CE, hCE, hEb⟩ := tj_E_ball g hg Cρ hCρ
  obtain ⟨CS, hCS, hSb⟩ := tj_S_ball g hg Cρ hCρ
  obtain ⟨CES, hCES, hESb⟩ := tj_ES_ball g hg Cρ hCρ
  refine ⟨2 * R * CES + R * CS * CE, by positivity, N₀, fun ρ hρ N hN hN2 b hb hb4 i j hij => ?_⟩
  obtain ⟨x0⟩ := mo_nonempty g Cρ ρ hρ
  have hN' : N₀ ≤ N := hN
  have hPm : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X)) :=
    ENNReal.measurable_ofReal.comp
      (Pfun_meas_of g s β Cρ a ρ hρ N (hKernel_meas_even g hg a ha ha' N).1)
  have hmWES : Measurable (Function.uncurry (fun x y => tj_E g b x y * tj_S g N x y)) :=
    (tj_E_meas g b).mul (tj_S_meas g N)
  have hsymES : ∀ x y, (fun x y => tj_E g b x y * tj_S g N x y) x y =
      (fun x y => tj_E g b x y * tj_S g N x y) y x := by
    intro x y
    show tj_E g b x y * tj_S g N x y = tj_E g b y x * tj_S g N y x
    rw [tj_E_symm g b x y, tj_S_symm g N x y]
  -- same pair
  have hsameint : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X i) (X j) *
      tj_E g b (X i) (X j) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
      ENNReal.ofReal R * ENNReal.ofReal (CES * q N * b ^ 2) := by
    have hcard : (insert j (insert i (∅ : Finset (Fin N)))).card ≤ 6 := by
      refine (Finset.card_insert_le _ _).trans ?_
      simp
    have hstep := tpp_pair_step g Cρ ρ hρ (fun X => ENNReal.ofReal (Pfun g s β a ρ X))
      (fun x y => tj_E g b x y * tj_S g N x y) hPm hmWES hsymES (ENNReal.ofReal R)
      (ENNReal.ofReal (CES * q N * b ^ 2)) i j hij ∅ (fun _ => x0) (by simp)
      (fun x => hRN ρ hρ N hN' hN2 _ hcard x)
      (fun x => hESb ρ hρ N hN2 b hb hb4 x)
    rw [tj_markLaw_empty] at hstep
    calc _ = ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) *
          (tj_E g b (X i) (X j) * tj_S g N (X i) (X j)) ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
          lintegral_congr (fun X => by ring)
      _ ≤ _ := hstep
  -- distinct pairs
  have hother : ∀ k l : Fin N, k ≠ l → ¬((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k) (X l) * tj_E g b (X i) (X j)
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
      ENNReal.ofReal R * ENNReal.ofReal (CS * (q N) ^ 3) * ENNReal.ofReal (CE * b ^ 3) := by
    intro k l hkl hno
    have hne : ¬((k = i ∨ k = j) ∧ (l = i ∨ l = j)) := by
      rintro ⟨h1, h2⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hkl (h1.trans h2.symm)
      · exact hno (Or.inl ⟨h1, h2⟩)
      · exact hno (Or.inr ⟨h1, h2⟩)
      · exact hkl (h1.trans h2.symm)
    have h := tpp_two g Cρ ρ hρ (fun X => ENNReal.ofReal (Pfun g s β a ρ X)) (tj_E g b) (tj_S g N)
      hPm (tj_E_meas g b) (tj_S_meas g N) (tj_E_symm g b) (tj_S_symm g N)
      (ENNReal.ofReal R) (ENNReal.ofReal (CE * b ^ 3)) (ENNReal.ofReal (CS * (q N) ^ 3))
      i j k l hij hkl hne
      (fun T hT x => hRN ρ hρ N hN' hN2 T hT x)
      (fun x => hEb ρ hρ b hb hb4 x)
      (fun x => hSb ρ hρ N hN2 x) (fun _ => x0)
    rw [tj_markLaw_empty] at h
    exact h
  -- combine
  set Ca : ℝ≥0∞ := ENNReal.ofReal R * ENNReal.ofReal (CES * q N * b ^ 2) with hCa
  set Cb : ℝ≥0∞ := ENNReal.ofReal R * ENNReal.ofReal (CS * (q N) ^ 3) * ENNReal.ofReal (CE * b ^ 3)
    with hCb
  have hterm : ∀ k l : Fin N, k ≠ l →
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k) (X l) * tj_E g b (X i) (X j)
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
        Ca * ((if k = i ∧ l = j then (1:ℝ≥0∞) else 0) + (if k = j ∧ l = i then (1:ℝ≥0∞) else 0))
          + Cb := by
    intro k l hkl
    by_cases h1 : k = i ∧ l = j
    · have hint : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k) (X l) *
          tj_E g b (X i) (X j) ∂(Measure.pi fun _ : Fin N => mu g ρ) =
          ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X i) (X j) *
          tj_E g b (X i) (X j) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
        simp only [h1.1, h1.2]
      rw [hint, if_pos h1]
      refine le_trans hsameint (le_trans ?_ le_self_add)
      exact le_mul_of_one_le_right zero_le (le_add_of_nonneg_right zero_le)
    · by_cases h2 : k = j ∧ l = i
      · have hint : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k) (X l) *
            tj_E g b (X i) (X j) ∂(Measure.pi fun _ : Fin N => mu g ρ) =
            ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X i) (X j) *
            tj_E g b (X i) (X j) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
          apply lintegral_congr
          intro X
          rw [h2.1, h2.2, tj_S_symm g N (X j) (X i)]
        rw [hint, if_neg h1, if_pos h2, zero_add, mul_one]
        exact le_trans hsameint le_self_add
      · rw [if_neg h1, if_neg h2, add_zero, mul_zero, zero_add]
        exact hother k l hkl (fun h => h.elim h1 h2)
  have hsum : ∑ k : Fin N, ∑ l ∈ Finset.Ioi k,
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k) (X l) * tj_E g b (X i) (X j)
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
      ∑ k : Fin N, ∑ l : Fin N, (Ca * ((if k = i ∧ l = j then (1:ℝ≥0∞) else 0) +
          (if k = j ∧ l = i then (1:ℝ≥0∞) else 0)) + Cb) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact le_trans (Finset.sum_le_sum (fun l hl => hterm k l (ne_of_lt (Finset.mem_Ioi.1 hl))))
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  refine hsum.trans ?_
  have hcompute : ∑ k : Fin N, ∑ l : Fin N, (Ca * ((if k = i ∧ l = j then (1:ℝ≥0∞) else 0) +
          (if k = j ∧ l = i then (1:ℝ≥0∞) else 0)) + Cb) = Ca + Ca + (N:ℝ≥0∞) * (N:ℝ≥0∞) * Cb := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, tj_count1, tj_count2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hCa' : Ca = ENNReal.ofReal (R * (CES * q N * b ^ 2)) := by
    rw [hCa, ENNReal.ofReal_mul hR.le]
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hCb' : Cb = ENNReal.ofReal (R * (CS * (q N) ^ 3) * (CE * b ^ 3)) := by
    rw [hCb, ENNReal.ofReal_mul (mul_nonneg hR.le (mul_nonneg hCS.le (pow_nonneg hq0 3))),
      ENNReal.ofReal_mul hR.le]
  have hN2' : (N:ℝ≥0∞) * (N:ℝ≥0∞) = ENNReal.ofReal ((N:ℝ) * (N:ℝ)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hA : 0 ≤ R * (CES * q N * b ^ 2) :=
    mul_nonneg hR.le (mul_nonneg (mul_nonneg hCES.le hq0) (sq_nonneg b))
  have hB : 0 ≤ R * (CS * (q N) ^ 3) * (CE * b ^ 3) :=
    mul_nonneg (mul_nonneg hR.le (mul_nonneg hCS.le (pow_nonneg hq0 3)))
      (mul_nonneg hCE.le (pow_nonneg hb.le 3))
  have hNN : 0 ≤ (N:ℝ) * (N:ℝ) := mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg N)
  rw [hcompute, hCa', hCb', hN2', ← ENNReal.ofReal_mul hNN, ← ENNReal.ofReal_add hA hA,
    ← ENNReal.ofReal_add (add_nonneg hA hA) (mul_nonneg hNN hB)]
  apply ENNReal.ofReal_le_ofReal
  have key : (2 * R * CES + R * CS * CE) * (q N * b ^ 2 + (N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3) -
      (R * (CES * q N * b ^ 2) + R * (CES * q N * b ^ 2) +
        (N:ℝ) * (N:ℝ) * (R * (CS * (q N) ^ 3) * (CE * b ^ 3))) =
      2 * R * CES * ((N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3) + R * CS * CE * (q N * b ^ 2) := by ring
  have hpos : 0 ≤ 2 * R * CES * ((N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3) + R * CS * CE * (q N * b ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hR.le) hCES.le)
        (mul_nonneg (mul_nonneg (sq_nonneg (N:ℝ)) (pow_nonneg hq0 3)) (pow_nonneg hb.le 3)))
      (mul_nonneg (mul_nonneg (mul_nonneg hR.le hCS.le) hCE.le) (mul_nonneg hq0 (sq_nonneg b)))
  linarith

/-- The velocity-linear term for the ordered pair `(i,j)` in direction `k`. -/
noncomputable def tj_T (g : Geometry) (N : ℕ) (b : ℝ) (i j : Fin N) (k : Fin 3)
    (W : Config g N) : ℝ≥0∞ :=
  ENNReal.ofReal |∑ m, inner ℝ (wk_dvec i j k m) (W m).2| * tj_Y g N b i j (configPos W)

theorem tj_T_meas (g : Geometry) (N : ℕ) (b : ℝ) (i j : Fin N) (k : Fin 3) :
    Measurable (tj_T g N b i j k) := by
  unfold tj_T
  refine Measurable.mul ?_ ((tj_Y_meas g N b i j).comp (pmz_configPos g N))
  refine ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)
  exact Finset.measurable_sum _ (fun m _ => measurable_const.inner (pmz_cfg_vel g m))

theorem tj_norm_bound {N : ℕ} (g : Geometry) (W : Config g N) (i j : Fin N) :
    ‖(W i).2 - (W j).2‖ ≤ ∑ k : Fin 3, |∑ m, inner ℝ (wk_dvec i j k m) (W m).2| := by
  by_cases hij : i = j
  · subst hij
    simp [wk_dvec]
  · have h : ∀ k : Fin 3, ∑ m, inner ℝ (wk_dvec i j k m) (W m).2 =
        inner ℝ (EuclideanSpace.single k (1:ℝ)) ((W i).2) -
          inner ℝ (EuclideanSpace.single k (1:ℝ)) ((W j).2) :=
      fun k => wk_dvec_inner i j hij k (fun m => (W m).2)
    calc ‖(W i).2 - (W j).2‖
        ≤ ∑ k : Fin 3, |inner ℝ (EuclideanSpace.single k (1:ℝ)) ((W i).2 - (W j).2)| :=
          wk_norm_le _
      _ = ∑ k : Fin 3, |∑ m, inner ℝ (wk_dvec i j k m) (W m).2| := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [h k, inner_sub_right]

/-- Real pointwise bound: the encounter speed is dominated by the velocity-linear terms. -/
theorem tj_enc_real {N : ℕ} (g : Geometry) (b : ℝ) (hb : 0 < b) (W : Config g N) :
    encounterSpeed g b W ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin 3,
      |∑ m, inner ℝ (wk_dvec i j k m) (W m).2| *
        (if pairDist g (configPos W) i j ≤ 2 * b then ((N:ℝ) * b)⁻¹ else 0) := by
  have hNb : 0 ≤ ((N:ℝ) * b)⁻¹ := inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) hb.le)
  have step1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (if pairDist g (configPos W) i j ≤ 2 * b then ‖(W i).2 - (W j).2‖ else 0) ≤
      ∑ i : Fin N, ∑ j : Fin N,
      (if pairDist g (configPos W) i j ≤ 2 * b then ‖(W i).2 - (W j).2‖ else 0) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun j _ _ => by split_ifs <;> simp))
  have step2 : ∀ i j : Fin N,
      (if pairDist g (configPos W) i j ≤ 2 * b then ‖(W i).2 - (W j).2‖ else 0) ≤
      ∑ k : Fin 3, |∑ m, inner ℝ (wk_dvec i j k m) (W m).2| *
        (if pairDist g (configPos W) i j ≤ 2 * b then (1:ℝ) else 0) := by
    intro i j
    split_ifs with h
    · simpa using tj_norm_bound g W i j
    · simp
  unfold encounterSpeed
  calc ((N:ℝ) * b)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (if pairDist g (configPos W) i j ≤ 2 * b then ‖(W i).2 - (W j).2‖ else 0)
      ≤ ((N:ℝ) * b)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if pairDist g (configPos W) i j ≤ 2 * b then ‖(W i).2 - (W j).2‖ else 0) :=
        mul_le_mul_of_nonneg_left step1 hNb
    _ ≤ ((N:ℝ) * b)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin 3,
        |∑ m, inner ℝ (wk_dvec i j k m) (W m).2| *
          (if pairDist g (configPos W) i j ≤ 2 * b then (1:ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
          Finset.sum_le_sum (fun j _ => step2 i j))) hNb
    _ = _ := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun k _ => ?_)))
        split_ifs <;> ring

theorem tj_ofReal_sum3 {N : ℕ} (f : Fin N → Fin N → Fin 3 → ℝ) (hf : ∀ i j k, 0 ≤ f i j k) :
    ENNReal.ofReal (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, ENNReal.ofReal (f i j k) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun k _ => hf i j k)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hf i j k))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hf i j k)]

/-- ENNReal pointwise bound along the live flow on `{J > 0}`. -/
theorem tj_point {N : ℕ} (g : Geometry) (b : ℝ) (hb : 0 < b) (W : Config g N) :
    (if 0 < Jlive g W then ENNReal.ofReal (encounterSpeed g b W) else 0) ≤
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin 3, tj_T g N b i j k W := by
  by_cases hJ : 0 < Jlive g W
  · rw [if_pos hJ]
    have hJ' : 0 < Jval g (configPos W) := hJ
    have hterm : ∀ i j : Fin N, ∀ k : Fin 3,
        ENNReal.ofReal (|∑ m, inner ℝ (wk_dvec i j k m) (W m).2| *
          (if pairDist g (configPos W) i j ≤ 2 * b then ((N:ℝ) * b)⁻¹ else 0)) =
        tj_T g N b i j k W := by
      intro i j k
      unfold tj_T tj_Y
      rw [if_pos hJ', mul_one, ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      split_ifs <;> simp [ENNReal.ofReal_zero, ENNReal.ofReal_mul]
    have hnn : ∀ i j k, 0 ≤ |∑ m, inner ℝ (wk_dvec i j k m) (W m).2| *
        (if pairDist g (configPos W) i j ≤ 2 * b then ((N:ℝ) * b)⁻¹ else 0) := by
      intro i j k
      refine mul_nonneg (abs_nonneg _) ?_
      split_ifs
      · exact inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) hb.le)
      · exact le_rfl
    calc ENNReal.ofReal (encounterSpeed g b W)
        ≤ ENNReal.ofReal (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin 3,
          |∑ m, inner ℝ (wk_dvec i j k m) (W m).2| *
            (if pairDist g (configPos W) i j ≤ 2 * b then ((N:ℝ) * b)⁻¹ else 0)) :=
          ENNReal.ofReal_le_ofReal (tj_enc_real g b hb W)
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin 3, ENNReal.ofReal
            (|∑ m, inner ℝ (wk_dvec i j k m) (W m).2| *
              (if pairDist g (configPos W) i j ≤ 2 * b then ((N:ℝ) * b)⁻¹ else 0)) :=
          tj_ofReal_sum3 _ hnn
      _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun k _ => hterm i j k)))
  · rw [if_neg hJ]
    exact zero_le

theorem tj_ofReal_sum2 {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ k l, 0 ≤ f k l) :
    ENNReal.ofReal (∑ k, ∑ l ∈ Finset.Ioi k, f k l) =
      ∑ k, ∑ l ∈ Finset.Ioi k, ENNReal.ofReal (f k l) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => hf k l))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => hf k l)]

theorem tj_ofReal_ite {N : ℕ} (g : Geometry) (X : Fin N → Position g) (k l : Fin N) :
    ENNReal.ofReal (if pairDist g X k l < q N then q N / pairDist g X k l else 0) =
      tj_S g N (X k) (X l) := by
  unfold pairDist tj_S
  split_ifs <;> simp

/-- Pointwise bound of the clause-(2) integrand on `{¬TwoClose}` by the pair weights. -/
theorem tj_integrand_le (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (hN : 2 ≤ N) (b : ℝ) (hb : 0 < b) (i j : Fin N) (k : Fin 3) (hij : i ≠ j)
    (X : Fin N → Position g) :
    Set.indicator {X : Fin N → Position g | ¬ TwoClosePairs g X}
        (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
          Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2)) * tj_Y g N b i j X) X ≤
      ∑ k' : Fin N, ∑ l' ∈ Finset.Ioi k', ENNReal.ofReal (4 * ((N:ℝ) * b)⁻¹) *
        (ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k') (X l') * tj_E g b (X i) (X j)) := by
  classical
  rw [Set.indicator_apply]
  split_ifs with hT
  · have hT' : ¬ TwoClosePairs g X := hT
    unfold tj_Y
    by_cases hJ : 0 < Jval g X
    · by_cases hd : pairDist g X i j ≤ 2 * b
      · have hS := lj_S_le g (by omega) X hT' hJ
        have hPnn : 0 ≤ Pfun g s β a ρ X := tpp_Pfun_nonneg g s β a ρ X
        have hSnn : 0 ≤ Sfun g X := zero_le_one.trans (transfer_S_ge_one g X)
        have hsq : Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2) ≤ 2 := wk_dvec_sqrt i j hij k
        have hsqnn : 0 ≤ Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2) := Real.sqrt_nonneg _
        have hq : 0 ≤ q N := by unfold q; positivity
        have hFnn : ∀ k' l' : Fin N, 0 ≤ (if pairDist g X k' l' < q N then q N / pairDist g X k' l'
            else 0) := by
          intro k' l'
          split_ifs
          · exact div_nonneg hq (by unfold pairDist; exact wk_dist_nonneg_pos g _ _)
          · exact le_rfl
        have hc : 0 ≤ ((N:ℝ) * b)⁻¹ := inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) hb.le)
        set T : ℝ := ∑ k' : Fin N, ∑ l' ∈ Finset.Ioi k', (if pairDist g X k' l' < q N then
          q N / pairDist g X k' l' else 0) with hTdef
        have hTnn : 0 ≤ T := Finset.sum_nonneg (fun k' _ => Finset.sum_nonneg
          (fun l' _ => hFnn k' l'))
        have hreal : Pfun g s β a ρ X * Sfun g X * Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2) *
            ((N:ℝ) * b)⁻¹ ≤ 4 * ((N:ℝ) * b)⁻¹ * Pfun g s β a ρ X * T := by
          have hS2 : Sfun g X ≤ 2 * T := hS
          have h1 : Pfun g s β a ρ X * Sfun g X * Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2) ≤
              Pfun g s β a ρ X * (2 * T) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hS2 hPnn) hsq hsqnn
              (mul_nonneg hPnn (by linarith))
          have h2 := mul_le_mul_of_nonneg_right h1 hc
          calc _ ≤ Pfun g s β a ρ X * (2 * T) * 2 * ((N:ℝ) * b)⁻¹ := h2
            _ = _ := by ring
        have hexp : 4 * ((N:ℝ) * b)⁻¹ * Pfun g s β a ρ X * T =
            ∑ k' : Fin N, ∑ l' ∈ Finset.Ioi k', (4 * ((N:ℝ) * b)⁻¹ * Pfun g s β a ρ X) *
              (if pairDist g X k' l' < q N then q N / pairDist g X k' l' else 0) := by
          rw [hTdef, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k' _ => by rw [Finset.mul_sum])
        have hcP : 0 ≤ 4 * ((N:ℝ) * b)⁻¹ * Pfun g s β a ρ X :=
          mul_nonneg (mul_nonneg (by norm_num) hc) hPnn
        rw [if_pos hd, if_pos hJ]
        have htE : tj_E g b (X i) (X j) = 1 := by
          unfold tj_E
          rw [if_pos (show distance g (X i).val (X j).val ≤ 2 * b from hd)]
        simp only [htE, mul_one]
        calc ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2)) *
              ENNReal.ofReal (((N:ℝ) * b)⁻¹)
            = ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
                Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2) * ((N:ℝ) * b)⁻¹) :=
              (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hPnn hSnn) hsqnn)).symm
          _ ≤ ENNReal.ofReal (4 * ((N:ℝ) * b)⁻¹ * Pfun g s β a ρ X * T) :=
              ENNReal.ofReal_le_ofReal hreal
          _ = _ := by
              rw [hexp, tj_ofReal_sum2 _ (fun k' l' => mul_nonneg hcP (hFnn k' l'))]
              refine Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun l' _ => ?_))
              rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hc) hPnn),
                ENNReal.ofReal_mul (mul_nonneg (by norm_num) hc), tj_ofReal_ite g X k' l',
                mul_assoc]
      · rw [if_neg hd, zero_mul, mul_zero]
        exact zero_le
    · rw [if_neg hJ, mul_zero, mul_zero]
      exact zero_le
  · exact zero_le

theorem tj_f_meas (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) (N : ℕ) (b : ℝ)
    (hP : Measurable (Pfun g s β a ρ : (Fin N → Position g) → ℝ)) (i j k l : Fin N) :
    Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k) (X l) * tj_E g b (X i) (X j)) := by
  have h1 : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X)) :=
    ENNReal.measurable_ofReal.comp hP
  have h2 : Measurable (fun X : Fin N → Position g =>
      Function.uncurry (tj_S g N) (X k, X l)) :=
    (tj_S_meas g N).comp ((measurable_pi_apply k).prodMk (measurable_pi_apply l))
  have h3 : Measurable (fun X : Fin N → Position g =>
      Function.uncurry (tj_E g b) (X i, X j)) :=
    (tj_E_meas g b).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact (h1.mul h2).mul h3

set_option maxHeartbeats 800000 in
theorem tj_part_b (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
      ∀ b : ℝ, 0 < b → b ≤ 1/4 →
        stoppedExpect g s β a ρ M A N t
          (fun W => if 0 < Jlive g W then ENNReal.ofReal (encounterSpeed g b W) else 0) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * b) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨Cv, hCv, hV⟩ := ThermalChaos.velocity_integration g hg s β Cρ hβ hCρ
  obtain ⟨N₁, hVN⟩ := hV a ha ha'
  obtain ⟨D, hD, N₂, hDN⟩ := tj_pair_sum g hg s β Cρ a hβ hCρ hrow
  refine ⟨24 * Cv * D, by positivity, max N₁ N₂, ?_⟩
  intro ρ heq N hN hN2 M A hM hA t ht b hb hb4
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hcl := (hVN ρ heq N hN1 hN2 M A hM hA t ht).2
  have hρ := heq.density
  have hτ := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN2 A hA).2.2.2.1 M
  have hS : MeasurableSet {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} :=
    measurableSet_lt measurable_const hτ
  have hflow : Measurable (fun Z : Config g N => liveFlow g s t Z) :=
    (FlowProofs.flow_measurable_proof g hg s N hN2).2.1.comp (measurable_const.prodMk measurable_id)
  have hP : Measurable (Pfun g s β a ρ : (Fin N → Position g) → ℝ) :=
    Pfun_meas_of g s β Cρ a ρ hρ N (hKernel_meas_even g hg a ha ha' N).1
  have hterm : ∀ i j : Fin N, ∀ k : Fin 3,
      stoppedExpect g s β a ρ M A N t (tj_T g N b i j k) ≤
        ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t)) *
          (4 * ((N:ℝ) * b)⁻¹ * (D * (q N * b ^ 2 + (N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3)))) := by
    intro i j k
    by_cases hij : i = j
    · subst hij
      have h0 : tj_T g N b i i k = fun _ => 0 := funext fun W => by
        unfold tj_T; simp [wk_dvec]
      rw [h0]
      unfold stoppedExpect
      simp
    · have hint : ∫⁻ X, Set.indicator {X : Fin N → Position g | ¬ TwoClosePairs g X}
          (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
            Real.sqrt (∑ m, ‖wk_dvec i j k m‖ ^ 2)) * tj_Y g N b i j X) X
          ∂(Measure.pi fun _ : Fin N => mu g ρ)
          ≤ ENNReal.ofReal (4 * ((N:ℝ) * b)⁻¹) *
            ENNReal.ofReal (D * (q N * b ^ 2 + (N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3)) := by
        refine (lintegral_mono (fun X => tj_integrand_le g s β a ρ N hN2 b hb i j k hij X)).trans ?_
        rw [lintegral_finsetSum' _ (fun k' _ => (Finset.measurable_sum (Finset.Ioi k') (fun l' _ =>
          (tj_f_meas g s β a ρ N b hP i j k' l').const_mul _)).aemeasurable)]
        have hsum : ∀ k' : Fin N, ∫⁻ X, ∑ l' ∈ Finset.Ioi k', ENNReal.ofReal (4 * ((N:ℝ) * b)⁻¹) *
            (ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k') (X l') * tj_E g b (X i) (X j))
            ∂(Measure.pi fun _ : Fin N => mu g ρ) =
            ∑ l' ∈ Finset.Ioi k', ENNReal.ofReal (4 * ((N:ℝ) * b)⁻¹) *
              ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tj_S g N (X k') (X l') * tj_E g b (X i) (X j)
                ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
          intro k'
          rw [lintegral_finsetSum' _ (fun l' _ => ((tj_f_meas g s β a ρ N b hP i j k' l').const_mul
            _).aemeasurable)]
          exact Finset.sum_congr rfl (fun l' _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
        rw [Finset.sum_congr rfl (fun k' _ => hsum k')]
        simp only [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hDN ρ hρ N hN2' hN2 b hb hb4 i j hij) zero_le
      have hc := hcl (tj_Y g N b i j) (fun _ => wk_dvec i j k) (tj_Y_meas g N b i j) measurable_const
      refine hc.trans ?_
      have hc0 : 0 ≤ 4 * ((N:ℝ) * b)⁻¹ := by
        have : (0:ℝ) ≤ ((N:ℝ) * b)⁻¹ := inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) hb.le)
        linarith
      have hD0 : 0 ≤ D * (q N * b ^ 2 + (N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3) := by
        have hq : 0 ≤ q N := by unfold q; positivity
        exact mul_nonneg hD.le (add_nonneg (mul_nonneg hq (sq_nonneg b))
          (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hq 3)) (pow_nonneg hb.le 3)))
      have hE0 : 0 ≤ Cv * Real.exp (β * (M + Kfun M A t)) := by positivity
      calc ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) * _
          ≤ ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) *
              (ENNReal.ofReal (4 * ((N:ℝ) * b)⁻¹) *
                ENNReal.ofReal (D * (q N * b ^ 2 + (N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3))) :=
            mul_le_mul_of_nonneg_left hint zero_le
        _ = ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t)) *
              (4 * ((N:ℝ) * b)⁻¹ * (D * (q N * b ^ 2 + (N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3)))) := by
            rw [ENNReal.ofReal_mul hE0, ENNReal.ofReal_mul hc0]
  have hsum := tpp_stopped_sum g s β a ρ M A N t (Finset.univ : Finset (Fin N × Fin N × Fin 3))
    (fun x => tj_T g N b x.1 x.2.1 x.2.2) hS hflow (fun x _ => tj_T_meas g N b x.1 x.2.1 x.2.2)
  calc stoppedExpect g s β a ρ M A N t
        (fun W => if 0 < Jlive g W then ENNReal.ofReal (encounterSpeed g b W) else 0)
      ≤ stoppedExpect g s β a ρ M A N t
          (fun W => ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N × Fin 3)),
            tj_T g N b x.1 x.2.1 x.2.2 W) := by
        unfold stoppedExpect
        refine lintegral_mono fun Z => ?_
        unfold Set.indicator
        split_ifs
        · exact (tj_point g b hb (liveFlow g s t Z)).trans
            (le_of_eq (by simp only [Fintype.sum_prod_type]))
        · exact zero_le
    _ = ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N × Fin 3)),
          stoppedExpect g s β a ρ M A N t (tj_T g N b x.1 x.2.1 x.2.2) :=
        hsum
    _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N × Fin 3)),
          ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t)) *
            (4 * ((N:ℝ) * b)⁻¹ * (D * (q N * b ^ 2 + (N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3)))) :=
        Finset.sum_le_sum fun x _ => hterm x.1 x.2.1 x.2.2
    _ ≤ ENNReal.ofReal (24 * Cv * D * Real.exp (β * (M + Kfun M A t)) * b) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hN0 : (N:ℝ) ≠ 0 := by
          have : (2:ℝ) ≤ N := by exact_mod_cast hN2
          linarith
        have hb0 : b ≠ 0 := hb.ne'
        have hpos : 0 ≤ Cv * D * Real.exp (β * (M + Kfun M A t)) := by positivity
        have hb2 : b ^ 2 ≤ b := by nlinarith
        have key : ((N * (N * 3) : ℕ) : ℝ) * (Cv * Real.exp (β * (M + Kfun M A t)) *
            (4 * ((N:ℝ) * b)⁻¹ * (D * (q N * b ^ 2 + (N:ℝ) ^ 2 * (q N) ^ 3 * b ^ 3))))
            = 12 * (Cv * D * Real.exp (β * (M + Kfun M A t))) * (b + b ^ 2) := by
          unfold q
          push_cast
          field_simp
          ring
        rw [key]
        nlinarith [mul_le_mul_of_nonneg_left hb2 hpos]

end ThermalChaos.PathsProofs
