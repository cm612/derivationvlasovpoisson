module

public import ChaosF.Section7.Proofs.SignedIncrFiber
public import ChaosF.Section7.Proofs.SignedIncrSupportedCoarseScore
public import ChaosF.Section7.Proofs.SignedIncrSplit

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped NNReal

/-- The fixed-right-coordinate fibre of the actual conditional kernel,
with the score paid at the coarse launch speed. -/
theorem signed_incr_conditional_absolute_fiber (Bs : ℕ → ℝ) :
    ∃ C C₀ C₁ : ℝ, 0<C ∧ 0<C₀ ∧ 0<C₁ ∧
      ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ) (Zh : Config N)
      (P : Prof) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ) (hρ : F.E.ε N ≤ scRho N)
      (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (A : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (y : Pos)
      (hne : (M e).1≠(M e).2) (t : ℝ) (ht : t∈Icc L.I.b L.T')
      (p : Pos → ℝ) (hp : Measurable p) (B V : ℝ) (hB : 0≤B) (hV : 0≤V)
      (hpb : ∀ x, 0≤p x ∧ p x≤B) (hps : ∀ x, 1<‖x‖ → p x=0)
      (hUnit : ((volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x))) {x | 1<‖x‖} = 0)
      (K : ℝ≥0) (hK : LipschitzWith K F.P.ω)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hb₁ : scBf N≤1) (hs : 8*scRf N ≤ scBf N) (hv : 2*Cf*scTau N ≤ scBf N/2)
      (hrho : scRho N ≤ scRf N/2) (hV' : V ≤ scRf N/2),
      let s := L.I.a
      let i := (M e).1
      let j := (M e).2
      let R := scRf N
      let w := min 1 ‖(F.rel s Zh i j F.α).2‖
      let Z (x : Pos) := shift Zh (freeze M A e (glue M ξ (Function.update ω e (x,y))))
      let Z₀ (x : Pos) := frozenRawArray Zh M ξ A ω e x
      let Y₀ (x : Pos) := (F.path s (Z₀ x) i t+F.corr s (Z₀ x) i j t).1
      let Q (x : Pos) := Qhat F L χ Zh (signedIncrRawLeft Zh M ξ A ω e x y) i j t
      let Y' (x : Pos) := ypos F L false (Z x) i j t
      let Q' (x : Pos) := Qhat F L χ Zh (Z x) i j t
      let D := fineK F.E F.Kt N
      let G (x : Pos) := (charge N*(F.mult s (Z x) i j*F.mark s (Z x) L.Em i j)) *
        inner ℝ (D (Y' x+Q' x)-D (Y' x)) (F.coef s (Z x) i j t)
      let μ := (volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x))
      scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖ →
      (∀ x, ‖x‖≤1 → F.mult s (Z x) i j≠0 → F.den s (Z x) i j=1) →
      (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ (frozenNormalize R Y₀) x) →
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y₀) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x∈ball (0:Pos) 3, ‖Q x‖≤V ∧ DifferentiableAt ℝ Q x ∧ ‖fderiv ℝ Q x‖ ≤ R/8) →
      ‖Q 0‖≤R/8 →
      Integrable G μ ∧ (∫ x, |G x| ∂μ) ≤ charge N*((3*Cf*w)*(V*(C*B*R^(-(3:ℝ))*
        (C₀+C₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2))))) := by
  obtain ⟨C,C₀,C₁,hC,hC₀,hC₁,hf⟩ := signed_incr_actual_absolute_fiber Bs
  refine ⟨C,C₀,C₁,hC,hC₀,hC₁,?_⟩
  intro F N n L χ Zh P T pad Cf cf h hP Λ hL hρ M hM ξ A ω e y hne t ht p hp B V hB hV hpb hps hUnit
    K hK hexp hb₁ hs hv hrho hV'
  dsimp only
  intro hw hden hY₀ hY₁ hQj hQ₀
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let R := scRf N
  let w := min 1 ‖(F.rel s Zh i j F.α).2‖
  let Z (x : Pos) := shift Zh (freeze M A e (glue M ξ (Function.update ω e (x,y))))
  let Z₀ (x : Pos) := frozenRawArray Zh M ξ A ω e x
  let Y₀ (x : Pos) := (F.path s (Z₀ x) i t+F.corr s (Z₀ x) i j t).1
  let v := (F.pred s (Z 0) j i t).1
  let Y := fun x => Y₀ x-v
  let Zraw := fun x => signedIncrRawLeft Zh M ξ A ω e x y
  let Q (x : Pos) := Qhat F L χ Zh (Zraw x) i j t
  let D := fineK F.E F.Kt N
  let u := fun x => F.mult s (Z x) i j*F.mark s (Z x) L.Em i j
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hR : 0<R := Real.rpow_pos_of_pos hN _
  have hb : 0<scBf N := Real.rpow_pos_of_pos hN _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hN _
  have hM₀ : 0≤3*Cf*w := mul_nonneg (mul_nonneg (by norm_num) h.env.data.C_pos.le)
    (le_min zero_le_one (norm_nonneg _))
  have ht' : t∈Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  have hZm : Measurable Z := by
    have hh : Measurable (fun x : Pos => Function.update ω e (x,y)) := by
      apply measurable_pi_iff.mpr
      intro k
      by_cases hk : k=e
      · subst k
        simp only [Function.update_self]
        exact measurable_id.prodMk measurable_const
      · simp only [Function.update_of_ne hk]
        exact measurable_const
    exact (xv_glue_freeze_shift_meas Zh ξ M A e).comp hh
  have hYm : Measurable Y := signed_incr_raw_left_measurable s Zh M ξ A ω e v P Bs T pad Cf cf h t ht'
  have hZraw : Measurable Zraw := by
    have he : Zraw = signedIncrRawProbe Zh (freeze M A e (glue M ξ (Function.update ω e (0,y)))) i :=
      funext (fun x => signed_incr_raw_left_probe Zh M ξ A ω e x y)
    rw [he]
    exact (signed_incr_raw_probe_continuous _ _ _).measurable
  obtain ⟨Qc,hQc,hQce⟩ := signed_incr_qhat_measurable L χ Zh P Bs T pad Cf cf h hL i j
  have hQm : Measurable Q := by
    have ha : Q = fun x => Qc (Zraw x,t) := funext (fun x => (hQce (Zraw x) t ht).symm)
    rw [ha]
    exact hQc.comp (hZraw.prodMk measurable_const)
  obtain ⟨hY,hY'⟩ := signed_incr_probe_sub_geometry Y₀ v R hR hY₀ hY₁
  apply hf L χ Zh P T pad Cf cf h hP hL hρ i j t ht Z hZm p hp B V (3*Cf*w)
    hB hV hM₀ hpb hps hUnit Y Q hYm hQm
  · intro x hx hux
    have hmult : F.mult s (Z x) i j≠0 := fun hz => hux (show u x = 0 by unfold u; rw [hz,zero_mul])
    have ha := signed_incr_relative_raw_left s t Zh M hM ξ A ω e x y hx hne (hden x hx hmult)
    exact ⟨ha.symm,by unfold Q Zraw; rw [signed_incr_raw_left_eq Zh M hM ξ A ω e x y hx]⟩
  · intro x hx hux hD
    have hx₃ : x ∈ ball (0:Pos) 3 := mem_ball.mpr (by rw [dist_zero_right]; linarith)
    have hq : ‖Qhat F L χ Zh (Z x) i j t‖≤R/2 := by
      have ha := (hQj x hx₃).1.trans hV'
      simpa only [Q,Zraw,signed_incr_raw_left_eq Zh M hM ξ A ω e x y hx] using ha
    exact (signed_incr_coarse_score_on_difference s Zh _ (signed_incr_frozen_unit M ξ A
      (Function.update ω e (x,y)) e) P Bs T pad Cf cf h hP K hK hexp hR hb hb₁ hs hv
      i j t ht' hw D _ hrho (fun _ hx => cap_fine_support h.env.cut h.ok.smoothed hε hρ hx.le)
      _ hq hD).2.2.1
  · exact fun x hx => (hQj x hx).1
  · exact hY
  · exact fun x hx => (hQj x hx).2.1
  · exact hY'
  · exact fun x hx => (hQj x hx).2.2
  · exact hQ₀

end ChaosF.S7
