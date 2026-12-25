module

public import ChaosF.Section7.Proofs.SignedIncrAbsolutePair
public import ChaosF.Section7.Proofs.SignedIncrMatchingGeometry
public import ChaosF.Section7.Proofs.SignedIncrAbsoluteScales
public import ChaosF.Section7.Proofs.SignedIncrOuterMarker
public import ChaosF.Section7.Proofs.SignedIncrGateScales
public import ChaosF.Section7.Proofs.SignedCoverBudgets
public import ChaosF.Section7.Proofs.SignedIncrOffsetDensity
public import ChaosF.Section6.Proofs.RestoreLogScale
public import ChaosF.Section6.Proofs.FrozenMeanConcreteJets
public import ChaosF.Section7.Proofs.SignedWeights
public import ChaosF.Section7.OuterRestartDefs

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped NNReal Topology

private theorem signed_incr_cutoff_lip (P : Prof) (hP : P.Ok) :
    ∃ K : ℝ≥0, LipschitzWith K P.φ := by
  have hc : Continuous (fun x => ‖fderiv ℝ P.φ x‖) := (hP.φ.smooth.continuous_fderiv (by simp)).norm
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a:=(1:ℝ)) (b:=2)).image hc).bddAbove
  let K : ℝ≥0 := ⟨max 0 M,le_max_left _ _⟩
  refine ⟨K,lipschitzWith_of_nnNorm_fderiv_le (hP.φ.smooth.differentiable (by simp)) ?_⟩
  intro x
  have hD : ‖fderiv ℝ P.φ x‖ ≤ K := by
    by_cases hx : x∈Icc (1:ℝ) 2
    · exact (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · have hx' : x<1 ∨ 2<x := by
        by_cases ha : x<1
        · exact Or.inl ha
        · exact Or.inr (lt_of_not_ge fun hh => hx ⟨le_of_not_gt ha,hh⟩)
      rcases hx' with h₁|h₂
      · have hh : P.φ =ᶠ[nhds x] (fun _ => 1) := by
          filter_upwards [Iio_mem_nhds h₁] with y hy using hP.φ.inner y (le_of_lt hy)
        simp only [hh.fderiv_eq,fderiv_fun_const,norm_zero]
        exact K.coe_nonneg
      · have hh : P.φ =ᶠ[nhds x] (fun _ => 0) := by
          filter_upwards [Ioi_mem_nhds h₂] with y hy using hP.φ.outer y (le_of_lt hy)
        simp only [hh.fderiv_eq,fderiv_fun_const,norm_zero]
        exact K.coe_nonneg
  exact_mod_cast hD

/-- The first, absolute-moment conjunct of the frozen increment estimate,
for the actual suffix displacement and the actual conditional law. -/
theorem signed_incr_absolute_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (A C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0<C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C*logScale N^m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C*logScale N^m) Zh S M →
      ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)) (e : Fin n) (ω : Fin n → Pos × Pos),
      (∫ x, |Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e| ∂(F.pairLaw L.I.a Zh M e)) ≤ (C'*logScale N)*(charge N/scRf N^2*dpair F L χ Zh M e) := by
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,2,fun F N L _ h => (hCf h.env.data.C_pos).elim⟩
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,2,fun F N L _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨K,K₀,hK,hK₀,hGeom⟩ := signed_incr_matching_geometry Bs Cf pad hCf.le hpad
  obtain ⟨Ca,C₀,C₂,hCa,hC₀,hC₂,hAbs⟩ := signed_incr_absolute_pair Bs
  obtain ⟨D,B,hD,hB,Nd,hDens⟩ := signed_incr_offset_density P hP Bs T pad Cf cf
  obtain ⟨Nd',hDens'⟩ := (show ∃ N₀, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ z, F.offLaw N s z {x | 1 < ‖x‖} = 0 by
    obtain ⟨C₀,_,N₀,h₀⟩ := offset_density_proof P hP Bs T pad Cf cf
    exact ⟨N₀,fun F N s hN h => (h₀ F N s hN h).2.2.1⟩)
  obtain ⟨H,hH,hXE⟩ := frozen_concrete_reference_field_jets T pad Cf cf hpad hCf.le
  obtain ⟨Lφ,hLφ⟩ := signed_incr_cutoff_lip P hP
  obtain ⟨Lω,hLω⟩ := frozen_speed_switch_lip P hP
  let Gate := 15625000+2000*max 0 (Bs 0)+250000*(500*max 0 (Bs 1)+168*(Lφ:ℝ)*max 0 (Bs 0))
  obtain ⟨Ng,hGate⟩ := signed_incr_gate_scales Cf C Gate m
  obtain ⟨Nr,hRows⟩ := signed_incr_row_map_scales pad Cf (125000*C) 0 m Bs H hpad hCf.le (by norm_num) (by linarith)
  obtain ⟨Na,hAs⟩ := signed_incr_absolute_scales
  obtain ⟨Nν,hν⟩ := cap_scales (2*Cf)
  obtain ⟨Ne,hNe⟩ := nc_small_scales Cf
  obtain ⟨Ns,hsmall⟩ := signed_incr_suffix_scales (2*K₀) 0
  obtain ⟨Nt,htight⟩ := signed_incr_suffix_scales (K*500000*C) m
  let J := 2+∑ k ∈ Finset.range 10,frozenJetConst Bs k
  have hJ : 2 ≤ J := by
    unfold J
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by unfold frozenJetConst; positivity))
  have hJ' (k : ℕ) (_ : 2 ≤ k) (hk : k ≤ 9) : frozenJetConst Bs k ≤ J := by
    have hh := Finset.single_le_sum (s:=Finset.range 10)
      (fun k _ => by unfold frozenJetConst; positivity : ∀ k∈Finset.range 10, 0 ≤ frozenJetConst Bs k)
      (Finset.mem_range.mpr (by omega : k<10))
    exact hh.trans (le_add_of_nonneg_left (by norm_num))
  let ℓ := (Real.log 2)⁻¹+2
  let C' := 192*Cf*Ca*B*(C₀+C₂*ℓ)*K+1
  have hℓ : 0 ≤ ℓ := by unfold ℓ; positivity
  have hC' : 0<C' := by unfold C'; positivity
  refine ⟨C',hC',max Nd (max Nd' (max Ng (max Nr (max Na (max Nν (max Ne (max Ns Nt))))))),?_⟩
  intro F N L hN h ho Zh S hS n M hM ξ A₁ e ω
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let Λ := C*logScale N^m
  let V := K*dpair F L χ Zh M e
  let R := scRf N
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hLf : LipschitzWith Lφ F.P.φ := h.prof.symm ▸ hLφ
  have hLw : LipschitzWith Lω F.P.ω := h.prof.symm ▸ hLω
  have hΛ : 0 ≤ Λ := (Nat.cast_nonneg _).trans (hS.comp i (hM.mem e).1)
  have hZ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hL : 1 ≤ logScale N := RepulsiveChaos.StepRest.step_logScale_one_le h.two
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hR : 0<R := Real.rpow_pos_of_pos hZ _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hZ _
  have hdp : 0 ≤ dpair F L χ Zh M e := signed_dpair_nonneg F L χ Zh M e
  have hV : 0 ≤ V := mul_nonneg hK.le hdp
  have hVbound : 0 ≤ (C'*logScale N)*(charge N/R^2*dpair F L χ Zh M e) := by positivity
  by_cases hAny : ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ 0<F.mult s (shift Zh η) i j
  swap
  · have hzero (x : Pos×Pos) : Xinc F L χ Zh M ξ A₁ (Function.update ω e x) e=0 := by
      let η := freeze M A₁ e (glue M ξ (Function.update ω e x))
      have hh := signed_incr_frozen_unit M ξ A₁ (Function.update ω e x) e
      have hm := (cap_mult_unit s (shift Zh η) hpF i j).1
      have hz : F.mult s (shift Zh η) i j=0 :=
        le_antisymm (le_of_not_gt (fun hpos => hAny ⟨η,hh,hpos⟩)) hm
      unfold Xinc incr
      rw [show F.mult s (shift Zh η) i j=0 from hz,zero_mul,zero_mul]
    simp only [hzero,abs_zero,integral_zero]
    exact hVbound
  obtain ⟨η,hηu,hm⟩ := hAny
  obtain ⟨hRτ,hΓ,hf,hy,hu,hVU,hrho⟩ := hAs N (by omega) h.two
  obtain ⟨_,_,_,_,_,hρ,hρr,hv₀,_⟩ := hν N (by omega) F.E.β h.env.beta
  have hv : 2*Cf*scTau N ≤ scBf N/4 := by
    nlinarith [show 0 ≤ scRf N/scTau N by positivity]
  obtain ⟨hexp,hs⟩ := hNe N (by omega)
  obtain ⟨hτs,hη,_,hb₁,hRow⟩ := hRows N (by omega) h.two
  have hRow' (B : ℝ) (hB' : B ≤ 125000/gz 2 N*Λ) :=
    hRow B (hB'.trans_eq (by unfold Λ; ring))
  have hGate' : gz 1 N*(2*gz (-3) N+Gate*Λ/gz 2 N+4*Cf*scTau N^2) ≤ 1 :=
    hGate N (by omega) h.two
  have hMs : 2*K₀*scTau N*T0 L ≤ R := by
    have hh := ((hsmall N (by omega) L ho.2.1).1)
    simp only [pow_zero,mul_one] at hh
    calc
      _ = 2*K₀*(scTau N*T0 L) := by ring
      _ ≤ _ := hh.trans (by linarith)
  have hm' : 0<F.mult s (shift Zh η) j i := by rwa [cap_mult_symm]
  have hd₁ := signed_incr_dprime_bound L χ P Bs T pad Cf cf A Λ h hpF ho.1
    Zh η hηu hexp hR hτ hf hy hu S hS i j (hM.mem e).1 hm
  have hd₂ := signed_incr_dprime_bound L χ P Bs T pad Cf cf A Λ h hpF ho.1
    Zh η hηu hexp hR hτ hf hy hu S hS j i (hM.mem e).2 hm'
  have hgz : 0<gz 2 N := Real.rpow_pos_of_pos hZ _
  have hgz₁ : 1 ≤ gz 2 N := by linarith [(div_le_iff₀ hgz).mp hΓ]
  have hT₀ : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hdt : 0 ≤ scTau N*T0 L := mul_nonneg hτ.le hT₀
  have hDV : V ≤ R/8 := by
    calc
      V ≤ K*((500000/gz 2 N*Λ)*(scTau N*T0 L)) := by
        unfold V dpair
        exact mul_le_mul_of_nonneg_left ((add_le_add hd₁ hd₂).trans_eq (by ring)) hK.le
      _ ≤ (K*500000*C)*logScale N^m*(scTau N*T0 L) := by
        have hh := div_le_self (by norm_num : (0:ℝ) ≤ 500000) hgz₁
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh hΛ) hdt) hK.le).trans_eq (by unfold Λ; ring)
      _ ≤ R/16 := (htight N (by omega) L ho.2.1).1
      _ ≤ _ := by linarith
  have hV' : V ≤ R/2 := hDV.trans (by linarith)
  obtain ⟨hμ,hpm,hpb,hps,_⟩ := hDens (by omega : Nd ≤ N) h (Zh i)
  obtain ⟨hν',_,_,_,_⟩ := hDens (by omega : Nd ≤ N) h (Zh j)
  have hUnit := hDens' F N s (by omega) h (Zh i)
  have hfast := (hM.visit e).2.1
  have hne := (hM.visit e).1
  have habs := hAbs L χ Zh P T pad Cf cf h hpF ho.1 hρ M hM.matching ξ A₁ ω e hne
    B V hB hV Lω hLw hexp hb₁ hs hv hrho hV' hpm hpb hps hUnit hμ hν' hfast
  have hG (y : Pos) (t : ℝ) (ht : t∈Icc L.I.b L.T') :=
    hGeom L χ Zh P T cf h hpF A Λ hΛ ho.1 ho.2.1 S hS M hM.matching ξ A₁ ω e
      (hM.mem e).1 (hM.mem e).2 y t ht hR hτ hτs hRτ hexp hMs hΓ hf hy hu hVU
      Lφ hLf hGate' H J (by linarith) hJ hJ'
      (fun u hu => ⟨(hXE h hτs (Zh i) u hu).1,(hXE h hτs (Zh i) u hu).2.2.1⟩)
      (fun u hu => ⟨(hXE h hτs (Zh i) u hu).2.1,(hXE h hτs (Zh i) u hu).2.2.2⟩)
      hη hRow' hDV
  refine (habs hG).trans ?_
  have hlog := restore_log_scale N h.two F.E.β h.env.beta
  have hcoef : C₀+C₂*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2) ≤ (C₀+C₂*ℓ)*logScale N := by
    calc
      _ ≤ C₀*logScale N+C₂*(ℓ*logScale N) :=
        add_le_add (le_mul_of_one_le_right hC₀.le hL) (mul_le_mul_of_nonneg_left hlog hC₂.le)
      _ = _ := by ring
  have hpref : 0 ≤ 192*Cf*Ca*B := by positivity
  calc
    _ ≤ (192*Cf*Ca*B*((C₀+C₂*ℓ)*logScale N))*(charge N/R^2*V) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hpref) (by positivity)
    _ = ((C'-1)*logScale N)*(charge N/R^2*dpair F L χ Zh M e) := by unfold C' V; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by positivity)

end ChaosF.S7
