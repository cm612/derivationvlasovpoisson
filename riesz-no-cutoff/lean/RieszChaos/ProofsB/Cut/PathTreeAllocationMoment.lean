module

public import RieszChaos.ProofsB.Cut.TreeAllocatedFactor
public import RieszChaos.ProofsB.Cut.PathTreeShellMass
public import RieszChaos.ProofsB.Cut.TreeIntegratedMeas
public import RieszChaos.ProofsB.Cut.PathTreeDiscard

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- Good-law moment of the actual block product for an allocated forest.
All logarithmic and positive power losses are explicit. -/
theorem cut_path_tree_allocation_moment (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D) (hlip : cut_path_lip_at D)
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (O P S W E : Type) [Fintype O] [Fintype P] [Fintype S] [Fintype W] [Fintype E]
    (B : O → CutTreeBlock N) (T : CutForest (N := N) (P ⊕ (S ⊕ W)) m),
    Nonempty (CutTreeAllocation (E := E) B T) →
    let G := cut_tri_good_marks D s N δ
    let h := signH D.row N
    let R := signRstar D.row N
    let d : ℝ := D.row.d
    let ν := ((Finset.range (Nat.log 2 N + 2)).card : ℝ≥0∞)
    (∫⁻ Z in G, ∏ a, ENNReal.ofReal (cut_tree_block_impulse D n N s (B a) Z)
      ∂productLaw (D.F N) s N) ≤
      ((2*4^m : ℝ≥0∞)^Module.finrank ℝ ((P ⊕ (S ⊕ W)) → Pos)) *
      (C * ENNReal.ofReal ((N:ℝ)^η))^(Fintype.card P+2*Fintype.card S+Fintype.card W+Fintype.card E) *
      ν^(2*Fintype.card S) * ENNReal.ofReal ((N:ℝ)⁻¹)^Fintype.card O *
      ENNReal.ofReal (h*R^(1+d))^Fintype.card P *
      ENNReal.ofReal (h*R^(2*d))^Fintype.card S *
      ENNReal.ofReal (signM D.row N)^Fintype.card W *
      ENNReal.ofReal (signA D.row N^(-1+d))^Fintype.card E := by
  obtain ⟨δ₁,hδ₁,C₁,hC₁,Hcap⟩ := cut_path_rep_cap D hlip hη
  obtain ⟨δ₂,hδ₂,C₂,hC₂,Hdiscard⟩ := cut_path_tree_discard_impulse D hlip hη
  obtain ⟨δ₃,hδ₃,C₃,hC₃,Hmass⟩ := cut_path_tree_shell_mass D henv hloc m hη
  let δ := min δ₁ (min δ₂ δ₃)
  let C := ENNReal.ofReal C₁ + ENNReal.ofReal C₂ + C₃
  refine ⟨δ,lt_min hδ₁ (lt_min hδ₂ hδ₃),C,by unfold C; finiteness,?_⟩
  filter_upwards [Hcap,Hdiscard,Hmass,eventually_ge_atTop (1:ℕ)] with N Hcap Hdiscard Hmass hN
  intro s hs n hn O P S W E _ _ _ _ _ B T hA G h R d ν
  obtain ⟨A⟩ := hA
  let μ := (productLaw (D.F N) s N).restrict G
  let F := fun a => cut_tree_integrated_factor D n N s (T.child a) (T.parent (T.child a))
  let X := ENNReal.ofReal ((N:ℝ)^η)
  let Dcap := ENNReal.ofReal (signA D.row N^(-1+d))
  let I := Finset.range (Nat.log 2 N + 2)
  let κ := ↥I
  let r := fun k : ℕ => R/(2:ℝ)^k
  let w := fun Z => (∏ a : P, F (.inl a) true none Z) * ∏ a : W, F (.inr (.inr a)) false none Z
  let S0 : S → P ⊕ (S ⊕ W) := fun a => Sum.inr (Sum.inl a)
  let Q := fun a Z => (F (S0 a) true none Z)^2
  let M := fun a (k : κ) Z => ENNReal.ofReal ((r k.val)^(-1+d)) *
    F (S0 a) true (some (r k.val)) Z
  let U := ((2*4^m : ℝ≥0∞)^Module.finrank ℝ ((P ⊕ (S ⊕ W)) → Pos)) *
      (C*X)^(Fintype.card P+Fintype.card S+Fintype.card W) *
      ENNReal.ofReal (h*R^(1+d))^Fintype.card P *
      ENNReal.ofReal (h*R^(2*d))^Fintype.card S *
      ENNReal.ofReal (signM D.row N)^Fintype.card W
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hδ₁' : δ ≤ δ₁ := min_le_left _ _
  have hδ₂' : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃' : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub (t : ℝ) (ht : δ ≤ t) : G ⊆ cut_tri_good_marks D s N t :=
    fun Z hz => ⟨hz.1,fun k => (hz.2 k).trans_le (Real.rpow_le_rpow_of_exponent_le hN' ht)⟩
  have hg : MeasurableSet G := cut_path_marks_measurable D (cut_path_trial D) s hs N δ
  have hmw : Measurable w := (Finset.measurable_fun_prod _ (fun _ _ =>
    cut_tree_integrated_factor_meas D n N s hN _ _ _ _)).mul
      (Finset.measurable_fun_prod _ (fun _ _ => cut_tree_integrated_factor_meas D n N s hN _ _ _ _))
  have hm (a k) : Measurable (M a k) :=
    measurable_const.mul (cut_tree_integrated_factor_meas D n N s hN _ _ _ _)
  have hr (k : ℕ) : 0 < r k ∧ r k ≤ R := by
    have hR : 0 < R := signRstar_pos D.row hN
    exact ⟨by dsimp [r]; positivity,div_le_self hR.le (one_le_pow₀ (by norm_num))⟩
  have hne (a : P ⊕ (S ⊕ W)) : T.child a ≠ T.parent (T.child a) :=
    fun he => (T.lower _ (T.active a)).ne (congrArg T.depth he.symm)
  have hCX : 0 ≤ C₁*(N:ℝ)^η := by positivity
  have hC1 : ENNReal.ofReal C₁ ≤ C := (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
  have hC2 : ENNReal.ofReal C₂ ≤ C := (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
  have hC3 : C₃ ≤ C := le_add_of_nonneg_left zero_le
  have hsq : ∀ᵐ Z ∂μ, ∀ a, Q a Z ≤ (ν*(C*X)) * ∑ k, M a k Z := by
    filter_upwards [ae_restrict_mem hg] with Z hz
    intro a
    let i := T.child (S0 a)
    let j := T.parent i
    have H' := cut_tree_rep_square D n N s hN hs i j (hne _) Z (C₁*(N:ℝ)^η)
      (fun k _ => Hcap s hs n hn i j Z (hne _) (hsub δ₁ hδ₁' hz) (r k) (hr k).1 (hr k).2)
    have hnon (k : ℕ) : 0 ≤ ∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k) u Z :=
      intervalIntegral.integral_nonneg (signH_pos D.row hN).le (fun u _ => by
        unfold cut_tree_shell_raw
        split <;> positivity)
    have HE := ENNReal.ofReal_le_ofReal H'
    change ENNReal.ofReal (∫ u in (0:ℝ)..h, |cut_raw D n N s i j u Z|)^2 ≤ _
    rw [← ENNReal.ofReal_pow (intervalIntegral.integral_nonneg (signH_pos D.row hN).le
      (fun u _ => abs_nonneg _) : 0 ≤ ∫ u in (0:ℝ)..h, |cut_raw D n N s i j u Z|)]
    refine HE.trans ?_
    change ENNReal.ofReal ((I.card:ℝ) * ∑ k ∈ I, (C₁*(N:ℝ)^η) * (r k)^(-1+d) *
      (∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k) u Z)) ≤ _
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg
        (mul_nonneg hCX (Real.rpow_nonneg (hr k).1.le _)) (hnon k)), ← Finset.sum_attach]
    change ν * (∑ k : κ, ENNReal.ofReal ((C₁*(N:ℝ)^η) * (r k.val)^(-1+d) *
      (∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k.val) u Z))) ≤ _
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have he : ENNReal.ofReal ((C₁*(N:ℝ)^η) * (r k.val)^(-1+d) *
        (∫ u in (0:ℝ)..h,cut_tree_shell_raw D n N s i j (r k.val) u Z)) =
          (ENNReal.ofReal C₁*X) * M a k Z := by
      rw [ENNReal.ofReal_mul (mul_nonneg hCX (Real.rpow_nonneg (hr k.val).1.le _)),
        ENNReal.ofReal_mul hCX,ENNReal.ofReal_mul hC₁,mul_assoc]
      rfl
    exact he.le.trans (mul_le_mul' (mul_le_mul' hC1 le_rfl) le_rfl)
  have hmass (x : S → κ) : (∫⁻ Z, (∏ a, M a (x a) Z) * w Z ∂μ) ≤ U := by
    have H' := Hmass s hs n hn P S W T (fun a => r (x a).val) (fun a => hr _) G
      (hsub δ₃ hδ₃') hg
    have heq : (fun Z => (∏ a, M a (x a) Z) * w Z) =
        fun Z => (∏ a : S, ENNReal.ofReal ((r (x a).val)^(-1+d))) *
        ((∏ a : P, F (.inl a) true none Z) *
          (∏ a : S, F (S0 a) true (some (r (x a).val)) Z) *
          (∏ a : W, F (.inr (.inr a)) false none Z)) := by
      funext Z
      dsimp only [M,w]
      rw [Finset.prod_mul_distrib]
      ac_rfl
    rw [heq,lintegral_const_mul _ ?_]
    · refine H'.trans ?_
      apply mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl) le_rfl) le_rfl
      exact pow_le_pow_left (mul_le_mul' hC3 le_rfl) _
    · exact ((Finset.measurable_fun_prod _ fun _ _ =>
        cut_tree_integrated_factor_meas D n N s hN _ _ _ _).mul
        (Finset.measurable_fun_prod _ fun _ _ =>
          cut_tree_integrated_factor_meas D n N s hN _ _ _ _)).mul
        (Finset.measurable_fun_prod _ fun _ _ =>
          cut_tree_integrated_factor_meas D n N s hN _ _ _ _)
  have hdiscard (Z : Config N) (hz : Z ∈ G) (e : E) :
      ENNReal.ofReal (cut_triple_abs_visit D n N s
        (B (A.occurrence (.inr (.inr e)))).i (B (A.occurrence (.inr (.inr e)))).j Z) ≤
        C*X*Dcap := by
    let a := B (A.occurrence (.inr (.inr e)))
    refine (ENNReal.ofReal_le_ofReal (Hdiscard s hs n hn a.i a.j a.pred_ne Z
      (hsub δ₂ hδ₂' hz))).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C₂*(N:ℝ)^η),ENNReal.ofReal_mul hC₂]
    exact mul_le_mul' (mul_le_mul' hC2 le_rfl) le_rfl
  let normalization := ENNReal.ofReal ((N:ℝ)⁻¹)^Fintype.card O * (C*X*Dcap)^Fintype.card E
  have hmwq : Measurable (fun Z => (∏ a, Q a Z) * w Z) :=
    (Finset.measurable_fun_prod _ (fun a _ =>
      (cut_tree_integrated_factor_meas D n N s hN _ _ _ _).pow_const 2)).mul hmw
  calc
    _ ≤ ∫⁻ Z, normalization * ((∏ a, Q a Z) * w Z) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hg] with Z hz
      refine (cut_tree_allocated_factor D n N s hN B T A Z (C*X*Dcap) (hdiscard Z hz)).trans_eq ?_
      dsimp only [normalization,Q,w,S0]
      ac_rfl
    _ ≤ normalization * ((ν*(C*X)*(Fintype.card κ:ℝ≥0∞))^Fintype.card S * U) := by
      rw [lintegral_const_mul _ hmwq]
      exact mul_le_mul' le_rfl (cut_tree_multi_shell μ Q M w hmw hm (ν*(C*X)) hsq U hmass)
    _ = _ := by
      have he : (Fintype.card κ:ℝ≥0∞) = ν := by simp [κ,I,ν]
      rw [he]
      dsimp only [normalization,U]
      simp only [mul_pow,pow_add,pow_mul,two_mul]
      ring

end RieszChaos.ProofsB
