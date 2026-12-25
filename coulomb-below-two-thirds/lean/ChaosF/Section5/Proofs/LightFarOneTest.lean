module
public import ChaosF.Section5.Proofs.LightFarCombine
public import ChaosF.Section5.Proofs.LightFarEventRates
public import ChaosF.Section5.Proofs.LightFarMeshRates

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Endpoint test for one shell and threshold; the deterministic
fast speed budget is provided by a common event, not resampled
for each level. -/
theorem light_far_one_test (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (T pad Cf cf a H : ℝ) (ha : 0<a) (hH : 0≤H) (hCf : 0<Cf) (hcf : 0<cf) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→
      ∀ N≥N₀,2≤N→∀ b∈Icc 0 T,b-scH N∈paddedWindow E.T pad→E.ε N≤scH N/4→
      ∀ k : ℕ,lightFarRadius k∈Icc (scH N) 1→∀ B≥aTh N,
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f b N) G ∧
        ∀ w∈G,(∑ j∈univ.filter (fun j=>logScale N^2<‖(w j).2‖),(1+‖(w j).2‖))≤H*likelihoodScale N→
          let y := lightFarRadius k
          let μ := RepulsiveChaos.markLaw E.f b
          ∃ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N ∧
            (Cs.card:ℝ)≤C*likelihoodScale N*(1/((N:ℝ)*y*B^2)+1/((N:ℝ)*y^2*B)) ∧
            ∀ i,‖(w i).1‖≤logScale N^2→‖(w i).2‖≤logScale N^2→
              ¬InBalls ((10+4*logScale N^2+4*Cf)*y) Cs (w i).1→
              ∀ u∈Icc (b-scH N) b,
                let U := fun z : Phase=>charge N • lightFarShell χ (E.K N) (scH N) k
                  ((E.φ u b (w i)).1-(E.φ u b z).1)
                ‖∑ j : Fin N,(U (w j)-∫ z,U z ∂μ)‖≤4*B := by
  obtain ⟨D,hD,hLip⟩ := light_far_shell_lip hχ
  obtain ⟨K,hK,Nf,hNf⟩ := light_fast_mass T pad Cf cf hCf hcf
  let C₀ := 4+128*((Cf*∫ v : Pos,Real.exp (-(cf*‖v‖)))*RepulsiveChaos.spatialBallConstant)
  have hc0 : 0≤(Cf*∫ v : Pos,Real.exp (-(cf*‖v‖)))*RepulsiveChaos.spatialBallConstant := by
    exact mul_nonneg (mul_nonneg hCf.le (integral_nonneg fun _=>Real.exp_nonneg _))
      (by unfold RepulsiveChaos.spatialBallConstant; positivity)
  have hC4 : 4≤C₀ := by unfold C₀; linarith
  have hCC : 128*((Cf*∫ v : Pos,Real.exp (-(cf*‖v‖)))*RepulsiveChaos.spatialBallConstant)≤C₀ := by unfold C₀; linarith
  obtain ⟨Nr,hNr⟩ := light_far_event_rates a C₀ ha (by linarith)
  obtain ⟨Nm,hNm⟩ := light_far_mesh_rates Cf D K hCf hD hK
  let C := 2000*C₀*(a+2)+4*(Cf+3)*H
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,max Nf (max Nr Nm),?_⟩
  intro E hE hET N hN h2 b hb hc hεh k hy B hB
  let y := lightFarRadius k
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hNR _
  obtain ⟨hh,_,_,hq,hp,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  have hbW : b∈paddedWindow E.T pad := ⟨by linarith [hb.1,hE.data.pad_pos],by linarith [hb.2,hE.data.pad_pos]⟩
  have hp1 : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hB0 : 0<B := (div_pos (coef_large_scales N h2).1 hh).trans_le hB
  have hy0 : 0<y := hh.trans_le hy.1
  have hmesh := (light_scales N h2).2.2.2
  obtain ⟨hr1,hr2⟩ := hNr N (by omega) h2 y B hy.1 hy.2 hB
  obtain ⟨hm1,hm2,hm3,hm4⟩ := hNm N (by omega) h2 y hy.1 hy.2
  have hfast := hNf E.f (hET ▸ hE.data) N (by omega) h2 b hb
  obtain ⟨G,hG,hG'⟩ := light_far_shell_event hχ hE h2 hε hh hh1 hbW hc k hy.1 hy.2 a B C₀ ha hB0 hC4 hCC hp1 hr1 hr2
  refine ⟨G,hG,?_⟩
  intro w hw hspeed y' μ
  obtain ⟨M,hM,hMrows⟩ := hG' w hw
  have hmean : (N:ℝ)*μ.real {z : Phase|‖z.2‖≤logScale N^2}ᶜ*(4*charge N/y^2)≤B := by
    have he : {z : Phase|‖z.2‖≤logScale N^2}ᶜ={z : Phase|logScale N^2<‖z.2‖} := by ext z; simp [not_le]
    rw [he]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfast hNR.le) (by positivity)).trans (hm3.trans hB)
  obtain ⟨Cs,hCs,hcard,hrows⟩ := light_far_combined_rows hχ hE h2 hε hh hh1 hbW hc k hy.1 hy.2 D B hD hB0
    (hLip E.ζ hE.cut (E.ε N) (scH N) hε hh hεh k hy.1) hm1 (hm2.trans hB) hmesh hm4 w M hMrows hmean
  refine ⟨Cs,hCs,hcard.trans ?_,hrows⟩
  let r1 := 1/((N:ℝ)*y*B^2)
  let r2 := 1/((N:ℝ)*y^2*B)
  have hspeed' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hspeed (show 0≤Cf+3 by positivity)) (show 0≤(4*charge N/y^2)/B by positivity)
  have hqeq : charge N=1/(N:ℝ) := by simp [charge,one_div]
  have hfc : (Cf+3)*(H*likelihoodScale N)*(4*charge N/y^2)/B=4*(Cf+3)*H*likelihoodScale N*r2 := by
    unfold r2
    rw [hqeq]
    ring
  have hhfc : (Cf+3)*(∑ j∈univ.filter (fun j=>logScale N^2<‖(w j).2‖),(1+‖(w j).2‖))*(4*charge N/y^2)/B≤
      4*(Cf+3)*H*likelihoodScale N*r2 := by rw [←hfc]; simpa [mul_div_assoc] using hspeed'
  change (M.card:ℝ)+_≤C*likelihoodScale N*(r1+r2)
  have hm' : (M.card:ℝ)≤2000*C₀*(a+2)*likelihoodScale N*(r1+r2) := hM
  have hr10 : 0≤r1 := by unfold r1; positivity
  have hr20 : 0≤r2 := by unfold r2; positivity
  unfold C
  nlinarith only [hm',hhfc,mul_nonneg (show 0≤4*(Cf+3)*H*likelihoodScale N by positivity) hr10]

end ChaosF.Proofs
