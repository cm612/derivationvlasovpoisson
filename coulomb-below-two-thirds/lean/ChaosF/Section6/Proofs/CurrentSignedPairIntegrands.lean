module
public import ChaosF.Section6.Proofs.CurrentSignedPairValue
public import ChaosF.Section6.Proofs.CurrentTcurExtension
public import ChaosF.Section6.Proofs.FrozenMeanIntegrand
public import ChaosF.Section6.Proofs.FrozenSpeed

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace

/-- Joint measurable versions of the shifted and unshifted current
integrands. Their bound on the integration interval is uniform over
the entire two-offset plane, including the null complement of the
supported offsets. -/
theorem current_pair_integrands {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (i j : Fin N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hP : P.Ok)
    (heρ : F.E.ε N≤scRho N) :
    ∃ G H : (Pos×Pos)×ℝ→ℝ,Measurable G ∧ Measurable H ∧
      (∀ xy t,t∈Icc L.I.a L.I.b→
        let Z := currentPairArray Zh i j xy
        G (xy,t)=inner ℝ (fineK F.E F.Kt N (ycur F L χ Zh Z i j t)) (F.coef L.I.a Z i j t) ∧
        H (xy,t)=inner ℝ (fineK F.E F.Kt N (F.rel L.I.a Z i j t).1) (F.coef L.I.a Z i j t)) ∧
      (∀ xy t,t∈Icc L.I.a L.I.b→
        |G (xy,t)|≤(2+max 0 (Bs 0))*(F.E.ε N^2)⁻¹*(2*Cf) ∧
        |H (xy,t)|≤(2+max 0 (Bs 0))*(F.E.ε N^2)⁻¹*(2*Cf)) := by
  have ha : 0≤L.I.a := hF.ok.start.trans hL.start
  have hb : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have he : 0<F.E.ε N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  obtain ⟨g₁,h₁,he₁⟩ := current_tcur_extension F L χ hχ Zh i j hF.env hF.two ha hb hL.order
  obtain ⟨g₂,h₂,he₂⟩ := current_tcur_extension F L χ hχ Zh j i hF.env hF.two ha hb hL.order
  let Z := currentPairArray Zh i j
  let p := fun x : (Pos×Pos)×ℝ=>(Z x.1,x.2)
  let X := fun x : (Pos×Pos)×ℝ=>(xvRel (F:=F) L.I.a i j (p x)).1
  let Q := fun x : (Pos×Pos)×ℝ=>g₁ x.2-g₂ x.2
  let V := fun x : (Pos×Pos)×ℝ=>frozenScoreExt (F:=F) L.I.a i j (p x)
  let K := fineK F.E F.Kt N
  have hZ : Measurable Z := Measurable.of_eval (fun k=>(current_pair_array_continuous Zh i j k).measurable)
  have hp : Measurable p := (hZ.comp measurable_fst).prodMk measurable_snd
  have hX : Measurable X := ((xv_rel_meas L.I.a i j P Bs T pad Cf cf hF).comp hp).fst
  have hQ : Measurable Q := (h₁.continuous.measurable.comp measurable_snd).sub
    (h₂.continuous.measurable.comp measurable_snd)
  have hPF : F.P.Ok := by rw [hF.prof]; exact hP
  have hV : Measurable V := (frozen_score_ext_meas L.I.a i j P Bs T pad Cf cf hF hPF).comp hp
  have hK : Measurable K := ((pi_core_continuous hF.env.cut he).sub hF.ok.smoothed.smooth.continuous).measurable
  let G := fun x : (Pos×Pos)×ℝ=>inner ℝ (K (X x+Q x)) (V x)
  let H := fun x : (Pos×Pos)×ℝ=>inner ℝ (K (X x)) (V x)
  have hG : Measurable G := (hK.comp (hX.add hQ)).inner hV
  have hH : Measurable H := (hK.comp hX).inner hV
  have hJ : ∀ t∈Icc L.I.a L.I.b,t∈Icc 0 F.E.T := fun _ ht=>⟨ha.trans ht.1,ht.2.trans hb⟩
  have hG_eq (xy : Pos×Pos) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
      G (xy,t)=inner ℝ (fineK F.E F.Kt N (ycur F L χ Zh (Z xy) i j t)) (F.coef L.I.a (Z xy) i j t) := by
    have hx := xv_rel_eq L.I.a i j (Z xy,t) (hJ t ht)
    have hv := frozen_score_ext_eq L.I.a i j (Z xy,t) (hJ t ht)
    dsimp [G,X,Q,V,p]
    rw [hx,hv,(he₁ t ht).1,(he₂ t ht).1]
    congr 2
    unfold ycur
    abel
  have hH_eq (xy : Pos×Pos) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
      H (xy,t)=inner ℝ (fineK F.E F.Kt N (F.rel L.I.a (Z xy) i j t).1) (F.coef L.I.a (Z xy) i j t) := by
    dsimp [H,X,V,p]
    rw [xv_rel_eq L.I.a i j (Z xy,t) (hJ t ht),frozen_score_ext_eq L.I.a i j (Z xy,t) (hJ t ht)]
  refine ⟨G,H,hG,hH,fun xy t ht=>⟨hG_eq xy t ht,hH_eq xy t ht⟩,?_⟩
  have hcap (x : Pos) : ‖fineK F.E F.Kt N x‖≤(2+max 0 (Bs 0))*(F.E.ε N^2)⁻¹ := by
    refine (cap_fine_bound hF.env.cut hF.ok.smoothed he heρ x).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ he.le (le_max_left _ _) 2)) (by positivity)
  intro xy t ht
  rw [hG_eq xy t ht,hH_eq xy t ht]
  have hcoef := frozen_coef_uniform L.I.a (Z xy) P Bs T pad Cf cf hF hPF i j t
    ⟨ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
  have hCf : 0≤Cf := hF.env.data.C_pos.le
  exact ⟨(abs_real_inner_le_norm _ _).trans (mul_le_mul (hcap _) hcoef (norm_nonneg _) (by positivity)),
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hcap _) hcoef (norm_nonneg _) (by positivity))⟩

end ChaosF.Proofs
