module
public import RepulsiveChaos.Step.Rest.RelativeDuhamel
public import RepulsiveChaos.Step.Rest.WeightedDwell
public import RepulsiveChaos.Step.Rest.BootstrapForceBound

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Relative-error bound on an arbitrary prefix assuming the simultaneous
bootstrap on that prefix. No assumption on any subsequent times. -/
theorem prefix_relative_bound (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,
    ∀ t ∈ Icc s.a s.b,
      (∀ v ∈ uIcc (stepLaunch s back) t,∀ e ∈ internalEdges s S,
        ‖relPosError s back e v‖/edgeRho s back e v ≤ 1/2) →
      ∀ e ∈ internalEdges s S,
        ‖relPosError s back e t‖/edgeRho s back e t ≤ C*logScale N^K*(spacingD N)^3/edgeRadius s back e+
          C*logScale N*edgeImpulse s back e/edgeSpeed s back e+
          C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
            spacingD N*edgeImpulse s back f/edgeRadius s back e) := by
  obtain ⟨C₁,hC₁,N₁,hweight⟩ := reference_pair_weighted_dwell δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  obtain ⟨C₂,hC₂,N₂,hdwell⟩ := reference_pair_dwell_sharp δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  obtain ⟨N₃,href⟩ := reference_pair_dist_upper δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  let C₃ := max Cdata 0*(4*Cgeom+2)
  let C := 1+8*C₁+8*C₂+Cgeom+C₃
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let K := max Kgeom 1
  refine ⟨C,hC,K,max (max N₁ (max N₂ N₃)) 2,?_⟩
  intro N hN s hs hδs hσs S hS back t ht hpref e he
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let D := spacingD N
  let q := charge N
  let L := logScale N
  let I := Icc s.a s.b
  let J := uIcc (stepLaunch s back) t
  let H := (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f)
  let ρ (f : EdgeLabel N) (v : ℝ) := edgeRho s back f v
  let k (f : EdgeLabel N) (v : ℝ) := q/(ρ f v)^2
  let r := edgeRadius s back e
  let u := edgeSpeed s back e
  let b := edgeImpulse s back e
  let g := fun v => ‖exteriorAcceleration s v e.1-exteriorAcceleration s v e.2‖
  let Z := fun v => ‖relPosError s back e v‖
  let A := fun v => ‖relAccelError s back e v‖
  have hD : 0 < D := by unfold D spacingD; positivity
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hL : 1 ≤ L := step_logScale_one_le hN2
  have hLp : 0 < L := by linarith
  have hε : 0 < coreRadius s.δ N := by unfold coreRadius; positivity
  have hρ (f : EdgeLabel N) (v : ℝ) : 0 < ρ f v := hε.trans_le (le_max_left _ _)
  have ⟨hei,hej,hij,hcomp⟩ := internalEdges_mem s S he
  have hExt := step_extrema_facts T pad Cdata cdata s hs back e hij.ne
  have hr : 0 < r := hε.trans_le hExt.2.1
  have hu : 0 < u := hExt.2.2.1
  have hb : 0 ≤ b := edgeImpulse_nn s back e
  have hrρ : r ≤ ρ e t := hExt.1.2 ⟨t,ht,rfl⟩
  have hl := launch_mem_step T pad Cdata cdata s hs back
  have hsub : J ⊆ I := fun v hv => ⟨(le_min hl.1 ht.1).trans hv.1,hv.2.trans (max_le hl.2 ht.2)⟩
  have hlen : s.b-s.a ≤ D := step_length_le_spacing T pad Cdata cdata s hs
  have hab : 0 ≤ s.b-s.a := sub_nonneg.mpr (ht.1.trans ht.2)
  have hgap (v : ℝ) (hv : v ∈ I) : |t-v| ≤ D := (abs_le.mpr ⟨by linarith [ht.1,hv.2],by linarith [ht.2,hv.1]⟩ : |t-v| ≤ s.b-s.a).trans hlen
  have hk (f : EdgeLabel N) (v : ℝ) : 0 ≤ k f v := div_nonneg hq (sq_nonneg _)
  have hclose (f : EdgeLabel N) (hf : f ∈ internalEdges s S) (v : ℝ) (hv : v ∈ J) :
      edgeForceNorm s v f ≤ 4*k f v := by
    have h := (div_le_iff₀ (hρ f v)).mp (hpref v hv f hf)
    have h' : ‖relPosError s back f v‖ ≤ ρ f v/2 := h.trans_eq (by ring)
    have hh := core_force_close (coreRadius s.δ N) s.σ hε (by rwa [hσs]) (by rw [hσs]; linarith)
      ((physical s v f.1).1-(physical s v f.2).1)
      ((refStep s back v f.1).1-(refStep s back v f.2).1) h'
    exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by unfold k ρ edgeRho pairDist; ring)
  have hreflim (v : ℝ) (hv : v ∈ I) : ‖E s.f v (refStep s back v e.1).1-E s.f v (refStep s back v e.2).1‖ ≤ C₃*L*D := by
    have hd := hs.2.2.2.2.2.2.1
    have hLip := reference_field_lip hd v (step_time_padded T pad Cdata cdata s hs v hv)
    have hnorm := hLip.norm_sub_le (refStep s back v e.1).1 (refStep s back v e.2).1
    have hh := href N ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN)))
      s hs hδs S hS back e he v hv
    have hCd : 0 < Cdata := hd.C_pos
    change ‖E s.f v (refStep s back v e.1).1-E s.f v (refStep s back v e.2).1‖ ≤ Cdata*pairDist (refStep s back v) e.1 e.2 at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hh hCd.le).trans_eq (by dsimp [C₃,L,D]; rw [max_eq_left hCd.le]; ring))
  have hpoint (v : ℝ) (hv : v ∈ J) :
      |t-v| * A v ≤ 8*(|t-v| * k e v)+8*D*(∑ f ∈ H,k f v)+D*g v+D*(C₃*L*D) := by
    have hrel := relative_force_split s S hS.1 v e he
    have hsum : (∑ f ∈ H,edgeForceNorm s v f) ≤ 4*(∑ f ∈ H,k f v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun f hf => hclose f (Finset.mem_filter.mp hf).1 v hv
    have hw : A v ≤ 8*k e v+8*(∑ f ∈ H,k f v)+g v+C₃*L*D := by
      have hh := norm_sub_le (force s.δ s.σ (physical s v) e.1-force s.δ s.σ (physical s v) e.2)
        (E s.f v (refStep s back v e.1).1-E s.f v (refStep s back v e.2).1)
      change A v ≤ _ at hh
      change _ ≤ 2*edgeForceNorm s v e+2*(∑ f ∈ H,edgeForceNorm s v f)+g v at hrel
      linarith [hclose e he v hv,hreflim v (hsub hv)]
    have hkv : 0 ≤ ∑ f ∈ H,k f v := Finset.sum_nonneg fun f _ => hk f v
    have hh := mul_le_mul_of_nonneg_left hw (abs_nonneg (t-v))
    have hgap' := hgap v (hsub hv)
    have h1 := mul_le_mul_of_nonneg_right hgap' hkv
    have h2 := mul_le_mul_of_nonneg_right hgap' (show 0 ≤ g v from norm_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right hgap' (show 0 ≤ C₃*L*D by positivity)
    linarith
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hbt,_⟩ := hsCopy
  have hρc (f : EdgeLabel N) : ContinuousOn (ρ f) I := by
    unfold ρ edgeRho pairDist I
    have hi (i : Fin N) := continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hbt back i)
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ => coreRadius s.δ N) (Icc s.a s.b)).sup' ((hi f.1).sub (hi f.2)).norm
  have hkc (f : EdgeLabel N) : ContinuousOn (k f) I :=
    continuousOn_const.div ((hρc f).pow 2) fun v _ => pow_ne_zero _ (hρ f v).ne'
  have hselfI : IntegrableOn (fun v => |t-v| * k e v) I :=
    ((continuousOn_const.sub continuousOn_id).abs.mul (hkc e)).integrableOn_compact isCompact_Icc
  have hothersI : IntegrableOn (fun v => ∑ f ∈ H,k f v) I :=
    integrable_finsetSum _ (fun f _ => (hkc f).integrableOn_compact isCompact_Icc)
  have hgI : IntegrableOn g I := (hS.2.2.2.2.2.2.2 e.1 hei e.2 hej hcomp).1
  let B := fun v => 8*(|t-v| * k e v)+8*D*(∑ f ∈ H,k f v)+D*g v+D*(C₃*L*D)
  have hBI : IntegrableOn B I :=
    ((((hselfI.const_mul 8).add (hothersI.const_mul (8*D))).add (hgI.const_mul D)).add (integrableOn_const (by simp [I] : volume I ≠ ⊤)))
  have hBnon (v : ℝ) : 0 ≤ B v := by
    unfold B
    have hkv : 0 ≤ ∑ f ∈ H,k f v := Finset.sum_nonneg fun f _ => hk f v
    positivity
  have hAI : IntegrableOn (fun v => |t-v| * A v) J :=
    (((continuousOn_const.sub continuousOn_id).abs.mul (relAccel_continuousOn T pad Cdata cdata s hs back e).norm).mono hsub).integrableOn_compact isCompact_uIcc
  have hduh := step_rel_duhamel T pad Cdata cdata s hs back e t ht
  change Z t ≤ ∫ v in J, |t-v| * A v at hduh
  have htotal : Z t ≤ ∫ v in I,B v :=
    hduh.trans ((setIntegral_mono_on hAI (hBI.mono_set hsub) measurableSet_uIcc hpoint).trans
      (setIntegral_mono_set hBI (Filter.Eventually.of_forall hBnon) (Filter.Eventually.of_forall hsub)))
  have hself := hweight N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S hS back e he t ht
  change (∫ v in I, |t-v| * k e v) ≤ C₁*ρ e t*L*b/u at hself
  have hothers : (∫ v in I,∑ f ∈ H,k f v) ≤ C₂*(∑ f ∈ H,edgeImpulse s back f) := by
    rw [integral_finsetSum H (fun f _ => (hkc f).integrableOn_compact isCompact_Icc),Finset.mul_sum]
    exact Finset.sum_le_sum fun f hf => (hdwell N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN)))
      s hs hδs S hS back f (Finset.mem_filter.mp hf).1).2
  have hgB : (∫ v in I,g v) ≤ Cgeom*L^Kgeom*D^2 := (hS.2.2.2.2.2.2.2 e.1 hei e.2 hej hcomp).2
  have hconstant : (∫ _ in I,D*(C₃*L*D)) ≤ C₃*L*D^3 := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal hab,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (by ring)
  have htotal' : Z t ≤ 8*(C₁*ρ e t*L*b/u)+8*D*(C₂*(∑ f ∈ H,edgeImpulse s back f))+
      D*(Cgeom*L^Kgeom*D^2)+C₃*L*D^3 := by
    refine htotal.trans ?_
    unfold B
    have hci : IntegrableOn (fun _ : ℝ => D*(C₃*L*D)) I := integrableOn_const (by simp [I] : volume I ≠ ⊤)
    have hsum1 := integral_add (((hselfI.const_mul 8).add (hothersI.const_mul (8*D))).add (hgI.const_mul D)) hci
    have hsum2 := integral_add ((hselfI.const_mul 8).add (hothersI.const_mul (8*D))) (hgI.const_mul D)
    have hsum3 := integral_add (hselfI.const_mul 8) (hothersI.const_mul (8*D))
    simp only [Pi.add_apply] at hsum1 hsum2 hsum3
    rw [hsum1,hsum2,hsum3,integral_const_mul,integral_const_mul,integral_const_mul]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hself (by norm_num))
      (mul_le_mul_of_nonneg_left hothers (by positivity))) (mul_le_mul_of_nonneg_left hgB hD.le)) hconstant
  change Z t/ρ e t ≤ C*L^K*D^3/r+C*L*b/u+C*(∑ f ∈ H,D*edgeImpulse s back f/r)
  have hpow : L^Kgeom ≤ L^K := pow_le_pow_right₀ hL (le_max_left _ _)
  have hpow' : L ≤ L^K := by simpa using pow_le_pow_right₀ hL (le_max_right Kgeom 1)
  have hsum : 0 ≤ ∑ f ∈ H,edgeImpulse s back f := Finset.sum_nonneg fun f _ => edgeImpulse_nn s back f
  have hs1 : (8*(C₁*ρ e t*L*b/u))/ρ e t ≤ C*L*b/u := by
    rw [show 8*(C₁*ρ e t*L*b/u)/ρ e t=8*C₁*L*b/u by field_simp [(hρ e t).ne',hu.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hLp.le) hb) hu.le
  have hs2 : (8*D*(C₂*(∑ f ∈ H,edgeImpulse s back f)))/ρ e t ≤ C*(∑ f ∈ H,D*edgeImpulse s back f/r) := by
    calc
      _ ≤ (8*D*(C₂*(∑ f ∈ H,edgeImpulse s back f)))/r := div_le_div_of_nonneg_left (by positivity) hr hrρ
      _ = (8*C₂)*(D*(∑ f ∈ H,edgeImpulse s back f)/r) := by ring
      _ ≤ C*(D*(∑ f ∈ H,edgeImpulse s back f)/r) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
      _ = _ := by rw [Finset.mul_sum,Finset.sum_div]
  have hs3 : (D*(Cgeom*L^Kgeom*D^2)+C₃*L*D^3)/ρ e t ≤ C*L^K*D^3/r := by
    calc
      _ ≤ (D*(Cgeom*L^Kgeom*D^2)+C₃*L*D^3)/r := div_le_div_of_nonneg_left (by positivity) hr hrρ
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hr.le
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hgeom.le) (by positivity : 0 ≤ D^3)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' hC₃) (by positivity : 0 ≤ D^3)
        have hh := mul_le_mul_of_nonneg_right (show Cgeom+C₃ ≤ C by dsimp [C]; linarith) (by positivity : 0 ≤ L^K*D^3)
        nlinarith
  refine (div_le_div_of_nonneg_right htotal' (hρ e t).le).trans ?_
  rw [add_div,add_div,add_div]
  rw [add_div] at hs3
  linarith

end RepulsiveChaos.StepRest
