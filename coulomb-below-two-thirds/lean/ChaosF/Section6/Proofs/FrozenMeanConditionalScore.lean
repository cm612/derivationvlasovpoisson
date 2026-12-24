module
public import ChaosF.Section6.Proofs.FrozenMeanConditionalForce
public import ChaosF.Section6.Proofs.FrozenMeanConcreteScore
public import ChaosF.Section6.Proofs.FrozenMeanOneSide
public import ChaosF.Section6.Proofs.FrozenMeanIntegrand
public import ChaosF.Section6.Proofs.FrozenWork

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory ChaosF.Proofs
open scoped RealInnerProductSpace ENNReal NNReal

/-- Convert the conditional signed vector estimate to the actual scored
integrand, including the two density and score replacement errors. -/
theorem frozen_mean_conditional_score {F : Pred} {N n : ℕ} {Bs : ℕ → ℝ}
    (s t : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (y : Pos)
    (P : Prof) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (ht : t∈Icc s F.θ) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (he : 0<F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hrho : scRho N ≤ scRf N)
    (hr : 0<scRf N) (hf : 0<scBf N) (hf₁ : scBf N ≤ 1) (hsmall : 8*scRf N ≤ scBf N)
    (hvel : 2*Cf*scTau N ≤ scBf N/2)
    (p b : Pos → ℝ) (hpm : Measurable p) (hbm : Measurable b) (hbi : Integrable b)
    (hpn : ∀ x, 0 ≤ p x) (hbn : ∀ x, 0 ≤ b x)
    (D₀ η B : ℝ) (hD₀ : 0 ≤ D₀) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hε : D₀*scRf N ≤ 1/2) (hpb : ∀ x, |p x-b x| ≤ D₀*scRf N*b x)
    (L : ℝ≥0) (hL : LipschitzWith L F.P.ω)
    (A : ℝ) (hA : 7 ≤ A)
    (hfast : scBf N/2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)
    (hguards : ∀ x : Pos×Pos, let i := (M e).1; let j := (M e).2
      let Z := frozenArray Zh M ξ Q ω e x
      F.den s Z i j=1 ∧ F.den s Z j i=1 ∧
      ‖(F.corr s Z i j t).1‖ ≤ scRf N ∧ ‖(F.corr s Z j i t).1‖ ≤ scRf N)
    (hforce : let D := fun x => fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ Q ω e (x,y)) (M e).1 (M e).2 t).1
      ‖∫ x, b x • D x‖ ≤ B*((scRho N/scRf N)^8+η) ∧ (∫ x, b x*‖D x‖) ≤ B) :
    let i := (M e).1
    let j := (M e).2
    let w := min 1 ‖(F.rel s Zh i j F.α).2‖
    let U := volume.withDensity (fun x => ENNReal.ofReal (p x))
    let C := 2*Cf + 4*(3*Cf*D₀+8*Cf+8*(L:ℝ)*Cf)
    |∫ x, frozenMeanIntegrand (F:=F) s Zh M ξ Q ω e ((x,y),t) ∂U| ≤ 
      (if ‖(F.rel s Zh i j t).1‖ ≤ A*scRf N then w else 0) * B*C*
        ((scRho N/scRf N)^8+η+scRf N/scBf N) := by
  let i := (M e).1
  let j := (M e).2
  let w := min 1 ‖(F.rel s Zh i j F.α).2‖
  let r := scRf N
  let c := scBf N
  let U := volume.withDensity (fun x => ENNReal.ofReal (p x))
  let G := fineK F.E F.Kt N
  let Z := fun x => frozenArray Zh M ξ Q ω e (x,y)
  let D := fun x => G (F.dz s (Z x) i j t).1
  let S := fun x => F.coef s (Z x) i j t
  let S₀ := F.coef s Zh i j t
  let C := 2*Cf+4*(3*Cf*D₀+8*Cf+8*(L:ℝ)*Cf)
  let E₀ := (scRho N/scRf N)^8+η
  have hposE : 0 ≤ E₀ := by unfold E₀; positivity
  have hCf := h.env.data.C_pos.le
  have hw : 0 ≤ w := by unfold w; positivity
  have hc : 0<c := hf
  have hr' : 0<r := hr
  have hxD (x : Pos) : frozenMeanIntegrand (F:=F) s Zh M ξ Q ω e ((x,y),t) = inner ℝ (D x) (S x) :=
    frozen_mean_integrand_eq s Zh M ξ Q ω e (x,y) t P Bs T pad Cf cf h ht
  simp_rw [hxD]
  change |∫ x, inner ℝ (D x) (S x) ∂U| ≤ 
    (if ‖(F.rel s Zh i j t).1‖ ≤ A*r then w else 0)*B*C*(E₀+r/c)
  have hgate (K : ℝ) (hK : 7 ≤ K) (x : Pos) (hh : K*r<‖(F.rel s Zh i j t).1‖) :
      D x=0 := by
    obtain ⟨hi,hj,hci,hcj⟩ := hguards (x,y)
    exact frozen_mean_coarse_gate s Zh _ (frozen_array_unit M ξ Q ω e (x,y)) i j t ht
      P Bs T pad Cf cf h hexp hr he heρ hrho hi hj hci hcj K hK hh
  by_cases hnear : ‖(F.rel s Zh i j t).1‖ ≤ A*r
  swap
  · rw [if_neg hnear]
    simp [fun x => hgate A hA x (lt_of_not_ge hnear)]
  rw [if_pos hnear]
  by_cases h7 : ‖(F.rel s Zh i j t).1‖ ≤ 7*r
  swap
  · have hz : (fun x => inner ℝ (D x) (S x)) = 0 := by
      funext x
      rw [hgate 7 le_rfl x (lt_of_not_ge h7),inner_zero_left,Pi.zero_apply]
    rw [hz]
    change |∫ _ : Pos, (0:ℝ) ∂U| ≤ _
    rw [integral_zero,abs_zero]
    unfold C
    positivity
  have hscore (x : Pos) := frozen_mean_concrete_score s Zh _ (frozen_array_unit M ξ Q ω e (x,y)) i j t ht
    P Bs T pad Cf cf h hP L hL hexp hr hf hf₁ hsmall hvel hfast h7
  have hS₀ : ‖S₀‖ ≤ 2*Cf*w := (hscore 0).1
  have hSb (x : Pos) : ‖S x‖ ≤ 3*Cf*w := (hscore x).2.1
  have hSd (x : Pos) : ‖S x-S₀‖ ≤ (8*Cf+8*(L:ℝ)*Cf)*(r/c)*w := (hscore x).2.2
  have hM₀ : Measurable (fun x : Pos => ((x,y),t)) := (measurable_id.prodMk measurable_const).prodMk measurable_const
  have hDm : Measurable D := by
    have hG := ((pi_core_continuous h.env.cut he).sub h.ok.smoothed.smooth.continuous).measurable
    have hh := hG.comp ((restore_position_ext_meas s Zh M ξ Q ω e P Bs T pad Cf cf h).comp hM₀)
    convert hh using 1
    funext x
    exact congrArg G (restore_position_ext_eq s Zh M ξ Q ω e (x,y) t P Bs T pad Cf cf h ht).symm
  have hSm : Measurable S := by
    have hh := (frozen_score_ext_meas s i j P Bs T pad Cf cf h hP).comp
      (((frozen_array_measurable Zh M ξ Q ω e).comp (measurable_id.prodMk (measurable_const (a:=y)))).prodMk (measurable_const (a:=t)))
    have ht' : t∈Icc 0 F.E.T := ⟨h.ok.start.trans (h.mem.1.trans ht.1),ht.2.trans h.ok.stop⟩
    convert hh using 1
    funext x
    exact (frozen_score_ext_eq s i j (Z x,t) ht').symm
  let cap := (2+max 0 (Bs 0))*(F.E.ε N^2)⁻¹
  have hcap (x : Pos) : ‖D x‖ ≤ cap := by
    have hh := frozen_fine_norm F Bs h.env.cut h.ok.smoothed he heρ (F.dz s (Z x) i j t).1
    refine hh.trans ?_
    split_ifs
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ he.le (le_max_left _ _) _
    · rw [mul_zero]
      unfold cap
      positivity
  have hbi' : Integrable (fun x => b x*‖D x‖) := by
    apply (hbi.mul_const cap).mono' (hbm.mul hDm.norm).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖b x*‖D x‖‖ ≤ b x*cap
    rw [Real.norm_of_nonneg (mul_nonneg (hbn x) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hcap x) (hbn x)
  have hside := frozen_mean_one_side p b hpm hbm hpn hbn (D₀*r) ((8*Cf+8*(L:ℝ)*Cf)*(r/c)*w)
    (3*Cf*w) (2*Cf*w) B (B*E₀) (by positivity) hε (by positivity) (by positivity) (by positivity)
    (by positivity) hpb D S S₀ hDm hSm (fun x _ => hSb x) (fun x _ => hSd x) hS₀ hbi' hforce.2 hforce.1
  refine hside.trans ?_
  have hrc : r ≤ r/c := (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hr'.le hf₁)
  have hErr : D₀*r*(3*Cf*w)+(8*Cf+8*(L:ℝ)*Cf)*(r/c)*w  ≤ 
      (3*Cf*D₀+8*Cf+8*(L:ℝ)*Cf)*(r/c)*w := by
    calc
      _ = (D₀*(3*Cf*w))*r+(8*Cf+8*(L:ℝ)*Cf)*(r/c)*w := by ring
      _ ≤ (D₀*(3*Cf*w))*(r/c)+(8*Cf+8*(L:ℝ)*Cf)*(r/c)*w :=
        add_le_add_left (mul_le_mul_of_nonneg_left hrc (mul_nonneg hD₀ (by positivity))) _
      _ = _ := by ring
  let C' := 4*(3*Cf*D₀+8*Cf+8*(L:ℝ)*Cf)
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hCc : 2*Cf ≤ C := le_add_of_nonneg_right hC'
  have hCc' : C' ≤ C := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ (B*E₀)*(2*Cf*w)+4*((3*Cf*D₀+8*Cf+8*(L:ℝ)*Cf)*(r/c)*w)*B := by gcongr
    _ = w*B*((2*Cf)*E₀+C'*(r/c)) := by unfold C'; ring
    _ ≤ w*B*(C*E₀+C*(r/c)) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hCc hposE)
        (mul_le_mul_of_nonneg_right hCc' (div_nonneg hr'.le hc.le))) (mul_nonneg hw hB)
    _ = _ := by ring

end ChaosF.S6
