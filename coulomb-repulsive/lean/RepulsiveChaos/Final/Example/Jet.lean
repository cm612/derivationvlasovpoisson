module
public import RepulsiveChaos.Final.Example.JetDefs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace RepulsiveChaos.ExampleSplit
open Set
open scoped ContDiff

variable {ι V V' U W W' Z : Type} [TopologicalSpace ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem jet_postcomp {w : V → ℝ} {β : ℝ} (m : ℕ) (L : W →L[ℝ] W') {g : ι → V → W}
    (hg : JetH w β m W g) : JetH w β m W' (fun i y => L (g i y)) := by
  induction m generalizing W W' with
  | zero =>
    rw [JetH] at hg ⊢
    obtain ⟨hc,⟨K,hK⟩,H,hH⟩ := hg
    refine ⟨L.continuous.comp hc,⟨‖L‖*K,?_⟩,‖L‖*H,?_⟩
    · intro i y
      calc
        ‖L (g i y)‖ ≤ ‖L‖ * ‖g i y‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (K*w y) := mul_le_mul_of_nonneg_left (hK i y) (norm_nonneg _)
        _ = _ := by ring
    · intro i y y' hy
      rw [← map_sub]
      calc
        _ ≤ ‖L‖ * ‖g i y-g i y'‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (H * ‖y-y'‖^β*w y) :=
          mul_le_mul_of_nonneg_left (hH i y y' hy) (norm_nonneg _)
        _ = _ := by ring
  | succ m ih =>
    rw [JetH] at hg ⊢
    obtain ⟨hc,hd,⟨K,hK⟩,hj⟩ := hg
    let A := ContinuousLinearMap.compL ℝ V W W' L
    have hder (i : ι) (y : V) :
        fderiv ℝ (fun y => L (g i y)) y = A (fderiv ℝ (g i) y) :=
      L.fderiv_comp_left (hd i y)
    refine ⟨L.continuous.comp hc,fun i => L.differentiable.comp (hd i),⟨‖A‖*K,?_⟩,?_⟩
    · intro i y
      rw [hder]
      calc
        _ ≤ ‖A‖*‖fderiv ℝ (g i) y‖ := A.le_opNorm _
        _ ≤ ‖A‖*(K*w y) := mul_le_mul_of_nonneg_left (hK i y) (norm_nonneg A)
        _ = _ := by ring
    · simpa only [hder] using ih A hj

theorem jet_add {w : V → ℝ} {β : ℝ} (m : ℕ) {g₁ g₂ : ι → V → W}
    (h₁ : JetH w β m W g₁) (h₂ : JetH w β m W g₂) : JetH w β m W (fun i y => g₁ i y + g₂ i y) := by
  induction m generalizing W with
  | zero =>
    rw [JetH] at h₁ h₂ ⊢
    obtain ⟨hc₁,⟨K₁,hK₁⟩,H₁,hH₁⟩ := h₁
    obtain ⟨hc₂,⟨K₂,hK₂⟩,H₂,hH₂⟩ := h₂
    refine ⟨hc₁.add hc₂,⟨K₁+K₂,?_⟩,H₁+H₂,?_⟩
    · intro i y
      exact (norm_add_le _ _).trans ((add_le_add (hK₁ i y) (hK₂ i y)).trans_eq (add_mul _ _ _).symm)
    · intro i y y' hy
      rw [show g₁ i y+g₂ i y-(g₁ i y'+g₂ i y') =
        (g₁ i y-g₁ i y')+(g₂ i y-g₂ i y') by abel]
      calc
        _ ≤ ‖g₁ i y-g₁ i y'‖+‖g₂ i y-g₂ i y'‖ := norm_add_le _ _
        _ ≤ H₁*‖y-y'‖^β*w y+H₂*‖y-y'‖^β*w y := add_le_add (hH₁ i y y' hy) (hH₂ i y y' hy)
        _ = _ := by ring
  | succ m ih =>
    rw [JetH] at h₁ h₂ ⊢
    obtain ⟨hc₁,hd₁,⟨K₁,hK₁⟩,hj₁⟩ := h₁
    obtain ⟨hc₂,hd₂,⟨K₂,hK₂⟩,hj₂⟩ := h₂
    have hder (i : ι) (y : V) :
        fderiv ℝ (fun y => g₁ i y+g₂ i y) y = fderiv ℝ (g₁ i) y+fderiv ℝ (g₂ i) y :=
      fderiv_add (hd₁ i y) (hd₂ i y)
    refine ⟨hc₁.add hc₂,fun i => (hd₁ i).add (hd₂ i),⟨K₁+K₂,?_⟩,?_⟩
    · intro i y
      rw [hder]
      exact (norm_add_le _ _).trans ((add_le_add (hK₁ i y) (hK₂ i y)).trans_eq (add_mul _ _ _).symm)
    · simpa only [hder] using ih hj₁ hj₂

theorem jet_reindex {ι' : Type} [TopologicalSpace ι'] {w : V → ℝ} {β : ℝ} (m : ℕ) {g : ι → V → W}
    (hg : JetH w β m W g) {h : ι' → ι} (hh : Continuous h) : JetH w β m W (fun i' y => g (h i') y) := by
  have hc : Continuous (fun p : ι' × V => (h p.1,p.2)) :=
    (hh.comp continuous_fst).prodMk continuous_snd
  induction m generalizing W with
  | zero =>
    rw [JetH] at hg ⊢
    obtain ⟨hgc,⟨K,hK⟩,H,hH⟩ := hg
    exact ⟨hgc.comp hc,⟨K,fun i => hK (h i)⟩,H,fun i => hH (h i)⟩
  | succ m ih =>
    rw [JetH] at hg ⊢
    obtain ⟨hgc,hd,⟨K,hK⟩,hj⟩ := hg
    exact ⟨hgc.comp hc,fun i => hd (h i),⟨K,fun i => hK (h i)⟩,ih hj⟩


theorem jet_precomp_affine {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (L : V' →L[ℝ] V) (c : V) {g : ι → V → W}
    (hg : JetH unitW β m W g) : JetH unitW β m W (fun i y => g i (L y + c)) := by
  have hc : Continuous (fun p : ι × V' => (p.1,L p.2+c)) :=
    continuous_fst.prodMk ((L.continuous.comp continuous_snd).add continuous_const)
  induction m generalizing W with
  | zero =>
    rw [JetH] at hg ⊢
    obtain ⟨hgc,⟨K,hK⟩,H,hH⟩ := hg
    refine ⟨hgc.comp hc,⟨K,fun i y => hK i (L y+c)⟩,(max H 0+2*max K 0)*‖L‖^β,?_⟩
    intro i y y' hy
    simp only [unitW,mul_one] at hK hH ⊢
    have hd : ‖(L y+c)-(L y'+c)‖ ≤ ‖L‖ * ‖y-y'‖ := by
      rw [add_sub_add_right_eq_sub,← map_sub]
      exact L.le_opNorm _
    have hdp : ‖L y+c-(L y'+c)‖^β ≤ ‖L‖^β * ‖y-y'‖^β := by
      rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hd hβ
    by_cases hs : ‖L y+c-(L y'+c)‖ ≤ 1
    · calc
        _ ≤ H * ‖L y+c-(L y'+c)‖^β := hH i _ _ hs
        _ ≤ (max H 0+2*max K 0)*‖L y+c-(L y'+c)‖^β :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left H 0,le_max_right K 0]) (by positivity)
        _ ≤ (max H 0+2*max K 0)*(‖L‖^β*‖y-y'‖^β) :=
          mul_le_mul_of_nonneg_left hdp (by positivity)
        _ = _ := by ring
    · have hlarge : 1 ≤ ‖L‖^β*‖y-y'‖^β := (Real.one_le_rpow (by linarith) hβ).trans hdp
      calc
        _ ≤ ‖g i (L y+c)‖+‖g i (L y'+c)‖ := norm_sub_le _ _
        _ ≤ 2*max K 0 := by linarith [hK i (L y+c),hK i (L y'+c),le_max_left K 0]
        _ ≤ max H 0+2*max K 0 := by linarith [le_max_right H 0]
        _ ≤ (max H 0+2*max K 0)*(‖L‖^β*‖y-y'‖^β) := le_mul_of_one_le_right (by positivity) hlarge
        _ = _ := by ring
  | succ m ih =>
    rw [JetH] at hg ⊢
    obtain ⟨hgc,hd,⟨K,hK⟩,hj⟩ := hg
    let A := (ContinuousLinearMap.compL ℝ V' V W).flip L
    have hT (y : V') : HasFDerivAt (fun y => L y+c) L y := L.hasFDerivAt.add_const c
    have hder (i : ι) (y : V') :
        fderiv ℝ (fun y => g i (L y+c)) y = A (fderiv ℝ (g i) (L y+c)) :=
      ((hd i (L y+c)).hasFDerivAt.comp y (hT y)).fderiv
    refine ⟨hgc.comp hc,fun i y => ((hd i (L y+c)).hasFDerivAt.comp y (hT y)).differentiableAt,⟨‖A‖*K,?_⟩,?_⟩
    · intro i y
      rw [hder]
      calc
        _ ≤ ‖A‖*‖fderiv ℝ (g i) (L y+c)‖ := A.le_opNorm _
        _ ≤ ‖A‖*(K*unitW (L y+c)) := mul_le_mul_of_nonneg_left (hK i _) (norm_nonneg A)
        _ = _ := by simp [unitW]
    · simpa only [hder] using jet_postcomp m A (ih hj)

theorem jet_const_unit {β : ℝ} (m : ℕ) (a : W) :
    JetH (ι := ι) (V := V) unitW β m W (fun _ _ => a) := by
  induction m generalizing W with
  | zero =>
    rw [JetH]
    refine ⟨continuous_const,⟨‖a‖,fun _ _ => by simp [unitW]⟩,0,?_⟩
    intro i y y' hy
    simp
  | succ m ih =>
    rw [JetH]
    simp only [fderiv_const_apply]
    exact ⟨continuous_const,fun _ => differentiable_const _,⟨0,fun _ _ => by simp [unitW]⟩,ih 0⟩

theorem jet_linear {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 1 ≤ m) (L : V →L[ℝ] W) :
    JetH unitW β m W (fun (_ : ι) y => L y) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [JetH]
    simp only [ContinuousLinearMap.fderiv]
    exact ⟨L.continuous.comp continuous_snd,fun _ => L.differentiable,⟨‖L‖,fun _ _ => by simp [unitW]⟩,jet_const_unit m L⟩


theorem jet_drop {w : V → ℝ} (hw : SlowW w) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : ℕ)
    {g : ι → V → W} (hg0 : ∃ K : ℝ, ∀ i y, ‖g i y‖ ≤ K * w y) (hg : JetH w β (m + 1) W g) :
    JetH w β m W g := by
  induction m generalizing W with
  | zero =>
    change Continuous (fun p : ι × V => g p.1 p.2) ∧
      (∀ i, Differentiable ℝ (g i)) ∧
      (∃ K : ℝ, ∀ i y, ‖fderiv ℝ (g i) y‖ ≤ K * w y) ∧
      JetH w β 0 (V →L[ℝ] W) (fun i y => fderiv ℝ (g i) y) at hg
    rw [JetH]
    obtain ⟨hc,hd,⟨K,hK⟩,hj⟩ := hg
    obtain ⟨hw0,A,hA⟩ := hw
    refine ⟨hc,hg0,max K 0*max A 0,?_⟩
    intro i y y' hy
    have hcap : ∀ x ∈ Metric.closedBall y 1, ‖fderiv ℝ (g i) x‖ ≤
        (max K 0*max A 0)*w y := by
      intro x hx
      have hx' : ‖y-x‖ ≤ 1 := by
        rw [Metric.mem_closedBall,dist_eq_norm] at hx
        simpa only [norm_sub_rev] using hx
      calc
        _ ≤ K*w x := hK i x
        _ ≤ max K 0*w x := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 x)
        _ ≤ max K 0*(A*w y) := mul_le_mul_of_nonneg_left (hA y x hx') (le_max_right _ _)
        _ ≤ max K 0*(max A 0*w y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 y)) (le_max_right _ _)
        _ = _ := by ring
    have hy' : y' ∈ Metric.closedBall y 1 := by
      rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
      exact hy
    have hh := (convex_closedBall y (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd i x) hcap (Metric.mem_closedBall_self (by norm_num)) hy'
    rw [norm_sub_rev (g i y') (g i y),norm_sub_rev y' y] at hh
    calc
      _ ≤ (max K 0*max A 0)*w y*‖y-y'‖ := hh
      _ ≤ (max K 0*max A 0)*w y*‖y-y'‖^β :=
        mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (norm_nonneg _) hy hβ1)
          (mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (hw0 y))
      _ = _ := by ring
  | succ m ih =>
    rw [JetH] at hg ⊢
    obtain ⟨hc,hd,hK,hj⟩ := hg
    exact ⟨hc,hd,hK,ih hK hj⟩

end RepulsiveChaos.ExampleSplit
