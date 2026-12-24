module

public import ChaosF.Section6.Proofs.StagedConditional
public import ChaosF.Section6.Proofs.StagedCosts
public import ChaosF.Section6.Proofs.StagedTerminal

@[expose] public section

namespace ChaosF.S6

open MeasureTheory Set
open scoped ENNReal BigOperators

theorem staged_sum_proof {n : ℕ} {Ω : Fin n → Type*} [∀ e, MeasurableSpace (Ω e)] (μ : ∀ e, Measure (Ω e)) [∀ e, IsProbabilityMeasure (μ e)]
    (X : Finset (Fin n) → (∀ e, Ω e) → Fin n → ℝ) (hX : ∀ C e, Measurable fun ω => X C ω e)
    (hind : ∀ C, ∀ e ∈ C, ∀ ω ω' : ∀ e, Ω e, (∀ d, d = e ∨ d ∉ C → ω d = ω' d) → X C ω e = X C ω' e)
    (v : ℝ) (hv : 0 < v) (hcap : ∀ C ω e, |X C ω e| ≤ v)
    (m : Fin n → ℝ) (hmean : ∀ C, ∀ e ∈ C, ∀ ω, |∫ x, X C (Function.update ω e x) e ∂(μ e)| ≤ m e)
    (sq : Fin n → ℝ) (hsq : ∀ e ω, ∫ x, X Finset.univ (Function.update ω e x) e ^ 2 ∂(μ e) ≤ sq e)
    (w : Fin n → Fin n → ℝ) (hw : ∀ e d, 0 ≤ w e d)
    (hstep : ∀ C P, C ⊆ P → ∀ e ∈ C, ∀ ω, ∫ x, |X C (Function.update ω e x) e - X P (Function.update ω e x) e| ∂(μ e) ≤ ∑ d ∈ P.erase e, w e d)
    (hprod : ∀ (κ : Fin n → ℕ) (S : Finset (Fin n)), ∫ ω, ∏ e ∈ S, |X {e} ω e - X (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi μ) ≤
      ∏ e ∈ S, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, w e d)
    (W : ℝ) (hW : ∑ e, ∑ d ∈ Finset.univ.erase e, w e d ≤ W) (M : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    Measure.pi μ {ω | (2 * M + 1) * ∑ e, m e + 10 * (Real.sqrt (t * ∑ e, sq e) + M * Real.sqrt (t * v * W) + 2 ^ M * v * t + W / 2 ^ M) < |∑ e, X {e} ω e|} ≤
      ENNReal.ofReal (2 ^ (M + 3) * Real.exp (-t)) := by
  classical
  have ht0 : 0 ≤ t := by linarith
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw i j).trans hW
  obtain ⟨c, hc0, hcdiv, hcrange, hcprice⟩ := stagedPrice_levels w Finset.univ
  let I (k j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => c k i = j)
  let C (k : ℕ) (i : Fin n) := stagedClass (c k) i
  have hparent (k j : ℕ) : I (k+1) j ⊆ I k (j/2) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hcdiv k i, h]⟩
  have hclass (k : ℕ) (i : Fin n) : C k i = I k (c k i) := rfl
  have hroot (i : Fin n) : C 0 i = Finset.univ := by ext j; simp [C, stagedClass, hc0]
  let r (k j : ℕ) : ℝ := ∑ i ∈ I (k+1) j, stagedRow w (c k) i
  have hr0 (k j : ℕ) : 0 ≤ r k j := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun d _ => hw i d
  have hprice (k : ℕ) : (∑ i, stagedRow w (c k) i) ≤ W / (2:ℝ)^k := by
    rw [stagedRow_sum, le_div_iff₀ (by positivity : 0 < (2:ℝ)^k), mul_comm]
    apply (hcprice k).trans
    rw [← stagedRow_sum]
    simpa [stagedRow, stagedClass] using hW
  have hr (k : ℕ) : ∑ j ∈ Finset.range (2^(k+1)), r k j ≤ W / (2:ℝ)^k := by
    change (∑ j ∈ Finset.range (2^(k+1)), ∑ i ∈ I (k+1) j, stagedRow w (c k) i) ≤ _
    rw [staged_sum_fibers (c (k+1)) _ (hcrange (k+1))]
    exact hprice k
  let Y (k j : ℕ) (i : Fin n) (ω : ∀ e, Ω e) :=
    X (I (k+1) j) ω i - X (I k (j/2)) ω i
  let cap (k j : ℕ) :=
    (∑ i ∈ I (k+1) j, (2*m i)) + Real.sqrt (2 * (2*v*r k j) * t) + (4/3)*(2*v)*t
  let B (k j : ℕ) : Set (∀ e, Ω e) := {ω | cap k j ≤ |∑ i ∈ I (k+1) j, Y k j i ω|}
  have hint (D : Finset (Fin n)) (i : Fin n) (ω : ∀ e, Ω e) :
      Integrable (fun x => X D (Function.update ω i x) i) (μ i) :=
    Integrable.of_bound ((hX D i).comp (measurable_update ω)).aestronglyMeasurable v
      (.of_forall fun x => by simpa [Real.norm_eq_abs] using hcap D (Function.update ω i x) i)
  have hYcap (k j : ℕ) (i : Fin n) (ω : ∀ e, Ω e) : |Y k j i ω| ≤ 2*v :=
    (abs_sub _ _).trans (by linarith [hcap (I (k+1) j) ω i, hcap (I k (j/2)) ω i])
  have hB (k j : ℕ) : Measure.pi μ (B k j) ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    have hdep (i : Fin n) (hi : i ∈ I (k+1) j) (ω ω' : ∀ e, Ω e)
        (hs : ∀ d, d = i ∨ d ∉ I (k+1) j → ω d = ω' d) : Y k j i ω = Y k j i ω' := by
      dsimp [Y]
      rw [hind _ i hi ω ω' hs, hind _ i (hparent k j hi) ω ω']
      intro d hd
      apply hs d
      exact hd.imp_right (fun hnot hin => hnot (hparent k j hin))
    have hm (i : Fin n) (hi : i ∈ I (k+1) j) (ω : ∀ e, Ω e) :
        |∫ x, Y k j i (Function.update ω i x) ∂(μ i)| ≤ 2*m i := by
      dsimp [Y]
      rw [integral_sub (hint _ _ _) (hint _ _ _)]
      exact (abs_sub _ _).trans (by linarith [hmean _ i hi ω, hmean _ i (hparent k j hi) ω])
    have hvar (ω : ∀ e, Ω e) :
        ∑ i ∈ I (k+1) j, ∫ x, (Y k j i (Function.update ω i x))^2 ∂(μ i) ≤ 2*v*r k j := by
      change _ ≤ 2*v*(∑ i ∈ I (k+1) j, stagedRow w (c k) i)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have heq : I k (j/2) = C k i := by
        rw [hclass]
        congr 1
        exact ((Finset.mem_filter.mp (hparent k j hi)).2).symm
      have hyi : Integrable (fun x => Y k j i (Function.update ω i x)) (μ i) :=
        (hint _ _ _).sub (hint _ _ _)
      have hys : Integrable (fun x => Y k j i (Function.update ω i x) ^ 2) (μ i) :=
        Integrable.of_bound (((hX _ i).sub (hX _ i)).comp (measurable_update ω) |>.pow_const 2).aestronglyMeasurable
          ((2*v)^2) (.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            gcongr
            exact hYcap k j i _)
      calc
        _ ≤ ∫ x, (2*v) * |Y k j i (Function.update ω i x)| ∂(μ i) := by
          refine integral_mono hys (hyi.abs.const_mul _) (fun x => ?_)
          rw [← sq_abs, pow_two]
          exact mul_le_mul_of_nonneg_right (hYcap k j i _) (abs_nonneg _)
        _ ≤ _ := by
          rw [integral_const_mul]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp [stagedRow, Y]
          rw [show stagedClass (c k) i = I k (j/2) from heq.symm]
          exact hstep _ _ (hparent k j) i hi ω
    exact staged_class_tail μ _ (Y k j) (fun i => (hX _ i).sub (hX _ i))
      hdep (2*v) (by positivity) (hYcap k j) (fun i => 2*m i) hm
      (2*v*r k j) (by have := hr0 k j; positivity) hvar t ht0
  let P := Measure.pi μ
  let F (k : ℕ) (ω : ∀ e, Ω e) := ∑ i, X (C k i) ω i
  let mass := ∑ i, m i
  let V := ∑ i, sq i
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ =>
    (integral_nonneg fun x => sq_nonneg (X Finset.univ (Function.update
      (fun j => Classical.choice (nonempty_of_isProbabilityMeasure (μ j))) i x) i)).trans
      (hsq i _)
  let cap0 := mass + Real.sqrt (2*V*t) + (4/3)*v*t
  let B0 : Set (∀ e, Ω e) := {ω | cap0 ≤ |F 0 ω|}
  have hB0 : P B0 ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    simpa [P, B0, cap0, mass, V, F, hroot] using
      staged_class_tail μ Finset.univ (fun i ω => X Finset.univ ω i) (hX Finset.univ)
        (hind Finset.univ) v hv (fun i ω => hcap Finset.univ ω i) m (hmean Finset.univ)
        V hV (fun ω => Finset.sum_le_sum fun i _ => hsq i ω) t ht0
  let D (i : Fin n) (ω : ∀ e, Ω e) := |X {i} ω i - X (C M i) ω i|
  let Bt : Set (∀ e, Ω e) := {ω | (2*v)*t + 2*(W/(2:ℝ)^M) ≤ ∑ i, D i ω}
  have hBt : P Bt ≤ ENNReal.ofReal (Real.exp (-t)) := by
    have hh := staged_terminal_tail P D (2*v) (by positivity)
      (fun i => continuous_abs.measurable.comp ((hX {i} i).sub (hX (C M i) i)))
      (fun i ω => abs_nonneg _) (fun i ω => (abs_sub _ _).trans
        (by linarith [hcap {i} ω i, hcap (C M i) ω i]))
      (stagedRow w (c M)) (fun i => Finset.sum_nonneg fun j _ => hw i j)
      (fun S => hprod (c M) S) t
    exact (measure_mono (fun ω hω => show (2*v)*t + 2*(∑ i, stagedRow w (c M) i) ≤
      ∑ i, D i ω from le_trans (by linarith [hprice M]) hω)).trans hh
  let Big : Set (∀ e, Ω e) :=
    (⋃ k ∈ Finset.range M, ⋃ j ∈ Finset.range (2^(k+1)), B k j) ∪ B0 ∪ Bt
  have hBig : P Big ≤ ENNReal.ofReal (2 ^ (M+3 : ℕ) * Real.exp (-t)) := by
    have h1 (k : ℕ) : P (⋃ j ∈ Finset.range (2^(k+1)), B k j) ≤
        ENNReal.ofReal ((2:ℝ)^(k+1) * (2*Real.exp (-t))) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ Finset.range (2^(k+1)), ENNReal.ofReal (2*Real.exp (-t)) :=
          Finset.sum_le_sum fun j _ => hB k j
        _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          simp
    have h2 : P (⋃ k ∈ Finset.range M, ⋃ j ∈ Finset.range (2^(k+1)), B k j) ≤
        ENNReal.ofReal ((∑ k ∈ Finset.range M, (2:ℝ)^(k+1)) * (2*Real.exp (-t))) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc
        _ ≤ ∑ k ∈ Finset.range M, ENNReal.ofReal ((2:ℝ)^(k+1) * (2*Real.exp (-t))) :=
          Finset.sum_le_sum fun k _ => h1 k
        _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_mul]
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add h2 hB0)) hBt).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow := staged_pow_sum M
    have hpow0 : 1 ≤ (2:ℝ)^M := one_le_pow₀ (by norm_num)
    rw [pow_add]
    nlinarith [Real.exp_pos (-t)]
  apply (measure_mono ?_).trans hBig
  intro ω hω
  by_contra hbad
  have hb0 : |F 0 ω| ≤ cap0 := le_of_lt (lt_of_not_ge fun h => hbad (Or.inl (Or.inr h)))
  have hbt : (∑ i, D i ω) ≤ (2*v)*t + 2*(W/(2:ℝ)^M) :=
    le_of_lt (lt_of_not_ge fun h => hbad (Or.inr h))
  have hbkj (k : ℕ) (hk : k < M) (j : ℕ) (hj : j < 2^(k+1)) :
      |∑ i ∈ I (k+1) j, Y k j i ω| ≤ cap k j := by
    apply le_of_lt (lt_of_not_ge ?_)
    intro h
    apply hbad
    left; left
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨Finset.mem_range.mpr hk,
      mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨Finset.mem_range.mpr hj, h⟩⟩⟩⟩
  have hstepF (k : ℕ) (hk : k < M) :
      |F (k+1) ω - F k ω| ≤
        2 * mass + 3 * Real.sqrt (t*v*W) + (2:ℝ)^(k+1) * ((4/3)*(2*v)*t) := by
    have he : F (k+1) ω - F k ω =
        ∑ j ∈ Finset.range (2^(k+1)), ∑ i ∈ I (k+1) j, Y k j i ω := by
      rw [show F (k+1) ω - F k ω =
          ∑ i, (X (C (k+1) i) ω i - X (C k i) ω i) by simp [F, Finset.sum_sub_distrib]]
      rw [← staged_sum_fibers (c (k+1)) _ (hcrange (k+1))]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      have hj' := (Finset.mem_filter.mp hi).2
      simp only [Y, hclass]
      rw [hj', ← hcdiv k i, hj']
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj =>
      hbkj k hk j (Finset.mem_range.mp hj)).trans ?_)
    simp only [cap, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [staged_sum_fibers (c (k+1)) _ (hcrange (k+1)), ← Finset.mul_sum]
    dsimp [mass]
    linarith only [staged_sqrt_budget k (r k) (hr0 k) v t W hv.le ht0 hW0 (hr k)]
  have htel : |F M ω - F 0 ω| ≤
      ∑ k ∈ Finset.range M, (2*mass + 3*Real.sqrt (t*v*W) + (2:ℝ)^(k+1)*((4/3)*(2*v)*t)) := by
    rw [← Finset.sum_range_sub (fun k => F k ω) M]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => hstepF k (Finset.mem_range.mp hk))
  have hfinal : |(∑ i, X {i} ω i) - F M ω| ≤ ∑ i, D i ω := by
    rw [show (∑ i, X {i} ω i) - F M ω = ∑ i, (X {i} ω i - X (C M i) ω i) by
      simp [F, Finset.sum_sub_distrib]]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsqrt : Real.sqrt (2*V*t) ≤ 2 * Real.sqrt (t*V) := by
    have h0 : 0 ≤ t*V := by positivity
    have h1 : 0 ≤ 2*V*t := by positivity
    have h2 : 0 ≤ 2*Real.sqrt (t*V) := by positivity
    apply le_of_sq_le_sq _ h2
    rw [Real.sq_sqrt h1, mul_pow, Real.sq_sqrt h0]
    nlinarith
  have hpow := staged_pow_sum M
  have hp : (1 : ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul] at htel
  have ha1 := abs_add_le ((∑ i, X {i} ω i) - F M ω) (F M ω - F 0 ω)
  have ha2 := abs_add_le (((∑ i, X {i} ω i) - F M ω) + (F M ω - F 0 ω)) (F 0 ω)
  have hz : ((∑ i, X {i} ω i) - F M ω) + (F M ω - F 0 ω) + F 0 ω = ∑ i, X {i} ω i := by ring
  rw [hz] at ha2
  change (2 * (M:ℝ) + 1) * mass + 10 * (Real.sqrt (t*V) + (M:ℝ) * Real.sqrt (t*v*W) +
    (2:ℝ)^M*v*t + W/(2:ℝ)^M) < |∑ i, X {i} ω i| at hω
  have h0 : 0 ≤ W / (2:ℝ)^M := by positivity
  have h1 : 0 ≤ (M:ℝ) * Real.sqrt (t*v*W) := by positivity
  have h2 := mul_le_mul_of_nonneg_right hp (show 0 ≤ v*t by positivity)
  have h3 := congrArg (fun x : ℝ => x * (v*t)) hpow
  dsimp [cap0] at hb0
  nlinarith [Real.sqrt_nonneg (t*V)]

end ChaosF.S6
