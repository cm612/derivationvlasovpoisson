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


theorem jet_bilin_norm (B : U →L[ℝ] W →L[ℝ] Z) (x : U) (y : W) :
    ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
  ((B x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))

theorem jet_bilin_bound {w₁ w₂ : V → ℝ} (hw₁ : ∀ y, 0 ≤ w₁ y) (hw₂ : ∀ y, 0 ≤ w₂ y)
    (B : U →L[ℝ] W →L[ℝ] Z) {u : ι → V → U} {v : ι → V → W}
    (hu : ∃ K : ℝ, ∀ i y, ‖u i y‖ ≤ K*w₁ y)
    (hv : ∃ K : ℝ, ∀ i y, ‖v i y‖ ≤ K*w₂ y) :
    ∃ K : ℝ, ∀ i y, ‖B (u i y) (v i y)‖ ≤ K*(w₁ y*w₂ y) := by
  obtain ⟨Ku,hKu⟩ := hu
  obtain ⟨Kv,hKv⟩ := hv
  refine ⟨‖B‖*max Ku 0*max Kv 0,?_⟩
  intro i y
  have h1 := (hKu i y).trans (mul_le_mul_of_nonneg_right (le_max_left Ku 0) (hw₁ y))
  have h2 := (hKv i y).trans (mul_le_mul_of_nonneg_right (le_max_left Kv 0) (hw₂ y))
  calc
    _ ≤ ‖B‖*‖u i y‖*‖v i y‖ := jet_bilin_norm B _ _
    _ ≤ ‖B‖*(max Ku 0*w₁ y)*(max Kv 0*w₂ y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg B)) h2 (norm_nonneg _)
        (mul_nonneg (norm_nonneg B) (mul_nonneg (le_max_right _ _) (hw₁ y)))
    _ = _ := by ring

theorem jet_prod {w₁ : V → ℝ} {w₂ : V → ℝ} (hw₁ : SlowW w₁) (hw₂ : SlowW w₂) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : ℕ) (B : U →L[ℝ] W →L[ℝ] Z) {u : ι → V → U} {v : ι → V → W}
    (hu0 : ∃ K : ℝ, ∀ i y, ‖u i y‖ ≤ K * w₁ y) (hv0 : ∃ K : ℝ, ∀ i y, ‖v i y‖ ≤ K * w₂ y)
    (hu : JetH w₁ β m U u) (hv : JetH w₂ β m W v) :
    JetH (fun y => w₁ y * w₂ y) β m Z (fun i y => B (u i y) (v i y)) := by
  induction m generalizing U W Z with
  | zero =>
    rw [JetH] at hu hv ⊢
    obtain ⟨huc,_,Hu,hHu⟩ := hu
    obtain ⟨hvc,_,Hv,hHv⟩ := hv
    obtain ⟨Ku,hKu⟩ := hu0
    obtain ⟨Kv,hKv⟩ := hv0
    obtain ⟨A,hA⟩ := hw₁.2
    refine ⟨(B.continuous.comp huc).clm_apply hvc,
      jet_bilin_bound hw₁.1 hw₂.1 B ⟨Ku,hKu⟩ ⟨Kv,hKv⟩,
      ‖B‖*(max Hu 0*max Kv 0+max Ku 0*max A 0*max Hv 0),?_⟩
    intro i y y' hy
    have h1 := (hHu i y y' hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Hu 0) (by positivity)) (hw₁.1 y))
    have h2 := (hKv i y).trans (mul_le_mul_of_nonneg_right (le_max_left Kv 0) (hw₂.1 y))
    have h3 : ‖u i y'‖ ≤ max Ku 0*max A 0*w₁ y := by
      calc
        _ ≤ Ku*w₁ y' := hKu i y'
        _ ≤ max Ku 0*w₁ y' := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw₁.1 _)
        _ ≤ max Ku 0*(A*w₁ y) := mul_le_mul_of_nonneg_left (hA y y' hy) (le_max_right _ _)
        _ ≤ max Ku 0*(max A 0*w₁ y) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw₁.1 _)) (le_max_right _ _)
        _ = _ := by ring
    have h4 := (hHv i y y' hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Hv 0) (by positivity)) (hw₂.1 y))
    rw [show B (u i y) (v i y)-B (u i y') (v i y') =
      B (u i y-u i y') (v i y)+B (u i y') (v i y-v i y') by simp only [map_sub]; rw [show (B (u i y) - B (u i y')) (v i y) = B (u i y) (v i y) - B (u i y') (v i y) from rfl]; abel]
    have h5 : ‖B (u i y-u i y') (v i y)‖ ≤
        ‖B‖*(max Hu 0*‖y-y'‖^β*w₁ y)*(max Kv 0*w₂ y) :=
      (jet_bilin_norm B _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg B)) h2
        (norm_nonneg _) (mul_nonneg (norm_nonneg B) (mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) (hw₁.1 y))))
    have h6 : ‖B (u i y') (v i y-v i y')‖ ≤
        ‖B‖*(max Ku 0*max A 0*w₁ y)*(max Hv 0*‖y-y'‖^β*w₂ y) :=
      (jet_bilin_norm B _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 (norm_nonneg B)) h4
        (norm_nonneg _) (mul_nonneg (norm_nonneg B) (mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (hw₁.1 y))))
    exact (norm_add_le _ _).trans ((add_le_add h5 h6).trans_eq (by ring))
  | succ m ih =>
    have hu' := jet_drop hw₁ hβ0 hβ1 m hu0 hu
    have hv' := jet_drop hw₂ hβ0 hβ1 m hv0 hv
    rw [JetH] at hu hv ⊢
    obtain ⟨huc,hud,hDu,huJ⟩ := hu
    obtain ⟨hvc,hvd,hDv,hvJ⟩ := hv
    have hder (i : ι) (y : V) :
        fderiv ℝ (fun y => B (u i y) (v i y)) y =
          B.precompR V (u i y) (fderiv ℝ (v i) y) + B.precompL V (fderiv ℝ (u i) y) (v i y) :=
      B.fderiv_of_bilinear (hud i y) (hvd i y)
    obtain ⟨K₁,hK₁⟩ := jet_bilin_bound hw₁.1 hw₂.1 (B.precompR V) hu0 hDv
    obtain ⟨K₂,hK₂⟩ := jet_bilin_bound hw₁.1 hw₂.1 (B.precompL V) hDu hv0
    refine ⟨(B.continuous.comp huc).clm_apply hvc,
      fun i y => (B.hasFDerivAt_of_bilinear (hud i y).hasFDerivAt (hvd i y).hasFDerivAt).differentiableAt,
      ⟨K₁+K₂,?_⟩,?_⟩
    · intro i y
      rw [hder]
      exact (norm_add_le _ _).trans ((add_le_add (hK₁ i y) (hK₂ i y)).trans_eq (add_mul _ _ _).symm)
    · simpa only [hder] using jet_add m (ih (B.precompR V) hu0 hDv hu' hvJ)
        (ih (B.precompL V) hDu hv0 huJ hv')



theorem jet_smooth_compact {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : ℕ) {ψ : V → W}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    JetH unitW β m W (fun (_ : ι) y => ψ y) := by
  induction m generalizing W with
  | zero =>
    obtain ⟨hd,hD⟩ := contDiff_infty_iff_fderiv.mp hψ
    obtain ⟨K,hK⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hD.continuous
    rw [JetH]
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hψ.continuous
    refine ⟨hψ.continuous.comp continuous_snd,⟨C,fun _ y => by simpa [unitW] using hC y⟩,max K 0,?_⟩
    intro i y y' hy
    have hh := (convex_univ : Convex ℝ (univ : Set V)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd x) (fun x _ => (hK x).trans (le_max_left K 0))
      (mem_univ y') (mem_univ y)
    simpa only [unitW,mul_one] using hh.trans
       (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (norm_nonneg _) hy hβ1) (le_max_right _ _))
  | succ m ih =>
    obtain ⟨hd,hD⟩ := contDiff_infty_iff_fderiv.mp hψ
    obtain ⟨K,hK⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hD.continuous
    rw [JetH]
    exact ⟨hψ.continuous.comp continuous_snd,fun _ => hd,⟨K,fun _ y => by simpa [unitW] using hK y⟩,
      ih hD (hc.fderiv (𝕜 := ℝ))⟩

theorem jet_mono_exponent {w : V → ℝ} {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) (m : ℕ)
    {g : ι → V → W} (hg : JetH w β m W g) : JetH w β' m W g := by
  induction m generalizing W with
  | zero =>
    rw [JetH] at hg ⊢
    obtain ⟨hc,hK,H,hH⟩ := hg
    by_cases hV : Subsingleton V
    · refine ⟨hc,hK,0,?_⟩
      intro i y y' hy
      rw [hV.elim y y']
      simp
    · haveI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
      obtain ⟨v,hv⟩ := exists_ne (0 : V)
      let q : V := (‖v‖+1)⁻¹ • v
      have hqn : q ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity : ‖v‖+1 ≠ 0)) hv
      have hq : ‖q‖ ≤ 1 := by
        unfold q
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (‖v‖+1)⁻¹)]
        rw [inv_mul_eq_div]
        exact (div_le_one (by positivity)).2 (by linarith)
      refine ⟨hc,hK,H,?_⟩
      intro i y y' hy
      have hcoef : 0 ≤ H*w y := by
        have hd : ‖y-(y+q)‖ = ‖q‖ := by rw [sub_add_cancel_left,norm_neg]
        have hh := hH i y (y+q) (by rw [hd]; exact hq)
        rw [hd,show H*‖q‖^β*w y = (H*w y)*‖q‖^β by ring] at hh
        exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hh) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hqn) _)
      calc
        _ ≤ H*‖y-y'‖^β*w y := hH i y y' hy
        _ = (H*w y)*‖y-y'‖^β := by ring
        _ ≤ (H*w y)*‖y-y'‖^β' := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hy hβ' hle) hcoef
        _ = _ := by ring
  | succ m ih =>
    rw [JetH] at hg ⊢
    exact ⟨hg.1,hg.2.1,hg.2.2.1,ih hg.2.2.2⟩



theorem jet_weighted_holder_of_deriv {w : V → ℝ} (hw : SlowW w) {β : ℝ} (hβ1 : β ≤ 1)
    {g : V → W} (hd : Differentiable ℝ g) (hb : ∃ K : ℝ, ∀ y, ‖fderiv ℝ g y‖ ≤ K*w y) :
    ∃ H : ℝ, ∀ y y', ‖y-y'‖ ≤ 1 → ‖g y-g y'‖ ≤ H*‖y-y'‖^β*w y := by
  obtain ⟨K,hK⟩ := hb
  obtain ⟨hw0,A,hA⟩ := hw
  refine ⟨max K 0*max A 0,?_⟩
  intro y y' hy
  have hcap : ∀ x ∈ Metric.closedBall y 1, ‖fderiv ℝ g x‖ ≤ (max K 0*max A 0)*w y := by
    intro x hx
    have hx' : ‖y-x‖ ≤ 1 := by
      rw [Metric.mem_closedBall,dist_eq_norm] at hx
      simpa only [norm_sub_rev] using hx
    calc
      _ ≤ K*w x := hK x
      _ ≤ max K 0*w x := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 x)
      _ ≤ max K 0*(A*w y) := mul_le_mul_of_nonneg_left (hA y x hx') (le_max_right _ _)
      _ ≤ max K 0*(max A 0*w y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 y)) (le_max_right _ _)
      _ = _ := by ring
  have hy' : y' ∈ Metric.closedBall y 1 := by
    rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
    exact hy
  have hh := (convex_closedBall y (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) hcap (Metric.mem_closedBall_self (by norm_num)) hy'
  rw [norm_sub_rev (g y') (g y),norm_sub_rev y' y] at hh
  calc
    _ ≤ (max K 0*max A 0)*w y*‖y-y'‖ := hh
    _ ≤ (max K 0*max A 0)*w y*‖y-y'‖^β :=
      mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (norm_nonneg _) hy hβ1)
        (mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (hw0 y))
    _ = _ := by ring

theorem jet_of_contDiff_succ {w : V → ℝ} (hw : SlowW w) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : ℕ)
    {g : V → W} (hg : ContDiff ℝ (m + 1) g)
    (hb : ∃ K : ℝ, ∀ j ≤ m + 1, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ K * w y) :
    JetH w β m W (fun (_ : ι) y => g y) := by
  induction m generalizing W with
  | zero =>
    rw [JetH]
    obtain ⟨K,hK⟩ := hb
    have hD : ∀ y, ‖fderiv ℝ g y‖ ≤ K*w y := by
      intro y
      simpa only [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] using hK 1 (by omega) y
    obtain ⟨H,hH⟩ := jet_weighted_holder_of_deriv hw hβ1 (hg.differentiable (by norm_num)) ⟨K,hD⟩
    exact ⟨hg.continuous.comp continuous_snd,⟨K,fun _ y => by simpa using hK 0 (by omega) y⟩,H,fun _ => hH⟩
  | succ m ih =>
    rw [JetH]
    obtain ⟨hd,_,hD⟩ := contDiff_succ_iff_fderiv.mp hg
    obtain ⟨K,hK⟩ := hb
    refine ⟨hg.continuous.comp continuous_snd,fun _ => hd,⟨K,?_⟩,?_⟩
    · intro i y
      simpa only [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] using hK 1 (by omega) y
    · apply ih hD
      refine ⟨K,fun j hj y => ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hK (j+1) (by omega) y

theorem jet_of_contDiff_zero {w : V → ℝ} (hw : SlowW w) (m : ℕ) {g : V → W} (hg : ContDiff ℝ m g)
    (hb : ∃ K : ℝ, ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ K * w y) :
    JetH w 0 m W (fun (_ : ι) y => g y) := by
  induction m generalizing W with
  | zero =>
    rw [JetH]
    obtain ⟨K,hK⟩ := hb
    obtain ⟨hw0,A,hA⟩ := hw
    have hB (y : V) : ‖g y‖ ≤ max K 0*w y :=
      (by simpa using hK 0 le_rfl y : ‖g y‖ ≤ K*w y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 _))
    refine ⟨hg.continuous.comp continuous_snd,⟨max K 0,fun _ => hB⟩,max K 0*(1+max A 0),?_⟩
    intro i y y' hy
    rw [Real.rpow_zero,mul_one]
    calc
      _ ≤ ‖g y‖+‖g y'‖ := norm_sub_le _ _
      _ ≤ max K 0*w y+max K 0*w y' := add_le_add (hB _) (hB _)
      _ ≤ max K 0*w y+max K 0*(max A 0*w y) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((hA y y' hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 _))) (le_max_right _ _))
      _ = _ := by ring
  | succ m ih =>
    rw [JetH]
    have hgs : ContDiff ℝ ((m : ℕ∞ω)+1) g := by exact_mod_cast hg
    obtain ⟨hd,_,hD⟩ := contDiff_succ_iff_fderiv.mp hgs
    obtain ⟨K,hK⟩ := hb
    refine ⟨hg.continuous.comp continuous_snd,fun _ => hd,⟨K,?_⟩,?_⟩
    · intro i y
      simpa only [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] using hK 1 (by omega) y
    · apply ih hD
      refine ⟨K,fun j hj y => ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hK (j+1) (by omega) y


theorem jet_to_contDiff {w : V → ℝ} {β : ℝ} (m : ℕ) {g : ι → V → W} (hg : JetH w β m W g) :
    (∀ i, ContDiff ℝ m (g i)) ∧
      (∃ K : ℝ, ∀ i y, ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j (g i) y‖ ≤ K * w y) ∧
      (∀ j ≤ m, Continuous (fun p : ι × V => iteratedFDeriv ℝ j (g p.1) p.2)) ∧
      ∃ H : ℝ, ∀ i y y', ‖y - y'‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (g i) y - iteratedFDeriv ℝ m (g i) y'‖ ≤ H * ‖y - y'‖ ^ β * w y := by
  induction m generalizing W with
  | zero =>
    rw [JetH] at hg
    obtain ⟨hc,hK,H,hH⟩ := hg
    refine ⟨fun i => contDiff_zero.2 (hc.comp (continuous_const.prodMk continuous_id)),⟨0,fun i y j hj hj' => by omega⟩,?_,H,?_⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ V W).symm.continuous.comp hc
    · intro i y y' hy
      simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map]
      exact hH i y y' hy
  | succ m ih =>
    rw [JetH] at hg
    obtain ⟨hc,hd,⟨K₀,hK₀⟩,hj⟩ := hg
    obtain ⟨hD,⟨K₁,hK₁⟩,hDc,H,hH⟩ := ih hj
    refine ⟨fun i => contDiff_succ_iff_fderiv.2 ⟨hd i,by simp,hD i⟩,?_,?_,H,?_⟩
    · by_cases hm : m = 0
      · subst m
        refine ⟨K₀,fun i y j hj hj' => ?_⟩
        obtain rfl : j = 1 := by omega
        simpa only [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] using hK₀ i y
      · refine ⟨K₀+K₁,fun i y j hj hj' => ?_⟩
        have hn₀ : 0 ≤ K₀*w y := (norm_nonneg _).trans (hK₀ i y)
        have hn₁ : 0 ≤ K₁*w y := (norm_nonneg _).trans (hK₁ i y 1 le_rfl (by omega))
        by_cases he : j = 1
        · subst j
          rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero,add_mul]
          linarith [hK₀ i y]
        · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rw [← norm_iteratedFDeriv_fderiv,add_mul]
          linarith [hK₁ i y k (by omega) (by omega)]
    · intro j hj
      cases j with
      | zero =>
        simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
        exact (continuousMultilinearCurryFin0 ℝ V W).symm.continuous.comp hc
      | succ j =>
        simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
        exact (continuousMultilinearCurryRightEquiv' ℝ j V W).symm.continuous.comp (hDc j (by omega))
    · intro i y y' hy
      simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
      rw [← (continuousMultilinearCurryRightEquiv' ℝ m V W).symm.map_sub,LinearIsometryEquiv.norm_map]
      exact hH i y y' hy



theorem jet_unit_slow (V : Type) [NormedAddCommGroup V] : SlowW (unitW : V → ℝ) := by
  refine ⟨fun _ => by simp [unitW],1,fun _ _ _ => by simp [unitW]⟩

theorem jet_drop_pos {w : V → ℝ} (hw : SlowW w) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) {g : ι → V → W} (hg : JetH w β (m+1) W g) :
    JetH w β m W g := by
  cases m with
  | zero => omega
  | succ m =>
    rw [JetH] at hg ⊢
    exact ⟨hg.1,hg.2.1,hg.2.2.1,jet_drop hw hβ0 hβ1 m hg.2.2.1 hg.2.2.2⟩

theorem jet_comp_bound {w : V → ℝ} {w' : V' → ℝ} (hw : SlowW w) (hw' : SlowW w')
    {g : V → W} (hg : ∃ K : ℝ, ∀ y, ‖g y‖ ≤ K*w y) {φ : ι → V' → V}
    (ht : ∃ A : ℝ, ∀ i y, w (φ i y) ≤ A*w' y) :
    ∃ K : ℝ, ∀ i y, ‖g (φ i y)‖ ≤ K*w' y := by
  obtain ⟨K,hK⟩ := hg
  obtain ⟨A,hA⟩ := ht
  refine ⟨max K 0*max A 0,fun i y => ?_⟩
  calc
    _ ≤ K*w (φ i y) := hK _
    _ ≤ max K 0*w (φ i y) := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _)
    _ ≤ max K 0*(A*w' y) := mul_le_mul_of_nonneg_left (hA i y) (le_max_right _ _)
    _ ≤ max K 0*(max A 0*w' y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw'.1 _)) (le_max_right _ _)
    _ = _ := by ring

theorem jet_comp {w : V → ℝ} {w' : V' → ℝ} (hw : SlowW w) (hw' : SlowW w') {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (m : ℕ) {g : V → W} (hg : JetH w β m W (fun (_ : Unit) => g))
    (hg0 : ∃ K : ℝ, ∀ y, ‖g y‖ ≤ K * w y) {φ : ι → V' → V}
    (hφ : 1 ≤ m → JetH unitW β m V φ)
    (hφc : Continuous (fun p : ι × V' => φ p.1 p.2)) (hL : ∃ L : ℝ, ∀ i y y', ‖φ i y - φ i y'‖ ≤ L * ‖y - y'‖)
    (htail : ∃ A : ℝ, ∀ i y, w (φ i y) ≤ A * w' y) :
    JetH w' β m W (fun i y => g (φ i y)) := by
  induction m generalizing W with
  | zero =>
    rw [JetH] at hg ⊢
    obtain ⟨hgc,_,H,hH⟩ := hg
    obtain ⟨C,hC⟩ := jet_comp_bound hw hw' hg0 htail
    obtain ⟨L,hL⟩ := hL
    obtain ⟨A,hA⟩ := htail
    obtain ⟨A',hA'⟩ := hw'.2
    have hgc' : Continuous g := hgc.comp (continuous_const.prodMk continuous_id : Continuous (fun y : V => ((),y)))
    refine ⟨hgc'.comp hφc,⟨C,hC⟩,(max H 0*max A 0+max C 0*(1+max A' 0))*(max L 0)^β,?_⟩
    intro i y y' hy
    have hd : ‖φ i y-φ i y'‖ ≤ max L 0*‖y-y'‖ :=
      (hL i y y').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hdp : ‖φ i y-φ i y'‖^β ≤ (max L 0)^β*‖y-y'‖^β := by
      rw [← Real.mul_rpow (le_max_right _ _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hd hβ0
    have hAw : w (φ i y) ≤ max A 0*w' y :=
      (hA i y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw'.1 y))
    have hC0 (z : V') : ‖g (φ i z)‖ ≤ max C 0*w' z :=
      (hC i z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw'.1 z))
    by_cases hs : ‖φ i y-φ i y'‖ ≤ 1
    · calc
        _ ≤ H*‖φ i y-φ i y'‖^β*w (φ i y) := hH () _ _ hs
        _ ≤ max H 0*‖φ i y-φ i y'‖^β*w (φ i y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hw.1 _)
        _ ≤ max H 0*((max L 0)^β*‖y-y'‖^β)*(max A 0*w' y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdp (le_max_right _ _)) hAw (hw.1 _) (by positivity)
        _ = (max H 0*max A 0)*(max L 0)^β*‖y-y'‖^β*w' y := by ring
        _ ≤ _ := by
          have hwpos := hw'.1 y
          apply mul_le_mul_of_nonneg_right _ hwpos
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [mul_nonneg (le_max_right C 0) (show 0 ≤ 1+max A' 0 by positivity)]
    · have hb : 1 ≤ (max L 0)^β*‖y-y'‖^β :=
        (Real.one_le_rpow (by linarith) hβ0).trans hdp
      have hw'' : w' y' ≤ max A' 0*w' y :=
        (hA' y y' hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw'.1 y))
      calc
        _ ≤ ‖g (φ i y)‖+‖g (φ i y')‖ := norm_sub_le _ _
        _ ≤ max C 0*w' y+max C 0*(max A' 0*w' y) := add_le_add (hC0 y)
          ((hC0 y').trans (mul_le_mul_of_nonneg_left hw'' (le_max_right _ _)))
        _ = max C 0*(1+max A' 0)*w' y := by ring
        _ ≤ (max H 0*max A 0+max C 0*(1+max A' 0))*w' y := by
          apply mul_le_mul_of_nonneg_right _ (hw'.1 _)
          linarith [mul_nonneg (le_max_right H 0) (le_max_right A 0)]
        _ ≤ ((max H 0*max A 0+max C 0*(1+max A' 0))*w' y)*((max L 0)^β*‖y-y'‖^β) :=
          le_mul_of_one_le_right (mul_nonneg (by positivity) (hw'.1 _)) hb
        _ = _ := by ring
  | succ m ih =>
    have hφJ := hφ (by omega)
    have hφm : 1 ≤ m → JetH unitW β m V φ := fun hm =>
      jet_drop_pos (jet_unit_slow V') hβ0 hβ1 m hm hφJ
    rw [JetH] at hg hφJ ⊢
    obtain ⟨hgc,hgd,hgb,hgj⟩ := hg
    obtain ⟨_,hφd,hφb,hφj⟩ := hφJ
    have hgc' : Continuous g := hgc.comp (continuous_const.prodMk continuous_id : Continuous (fun y : V => ((),y)))
    obtain ⟨Kd,hKd⟩ := hgb
    have hgd0 : ∃ K : ℝ, ∀ y, ‖fderiv ℝ g y‖ ≤ K*w y := ⟨Kd,hKd ()⟩
    have hDc := ih hgj hgd0 hφm
    have hD0 := jet_comp_bound hw hw' hgd0 htail
    let B := ContinuousLinearMap.compL ℝ V' V W
    have hprod := jet_prod hw' (jet_unit_slow V') hβ0 hβ1 m B hD0 hφb hDc hφj
    have hder (i : ι) (y : V') : fderiv ℝ (fun y => g (φ i y)) y =
        B (fderiv ℝ g (φ i y)) (fderiv ℝ (φ i) y) := fderiv_comp y (hgd () (φ i y)) (hφd i y)
    obtain ⟨K,hK⟩ := jet_bilin_bound hw'.1 (jet_unit_slow V').1 B hD0 hφb
    refine ⟨hgc'.comp hφc,fun i y => (hgd () (φ i y)).comp y (hφd i y),⟨K,?_⟩,?_⟩
    · intro i y
      rw [hder]
      simpa only [unitW,mul_one] using hK i y
    · have he : (fun y : V' => w' y*unitW y) = w' := by funext y; simp [unitW]
      rw [he] at hprod
      simpa only [hder] using hprod


end RepulsiveChaos.ExampleSplit
