module
public import ChaosF.Section6.Proofs.CurrentWeightedColourEvent
public import ChaosF.Section6.Proofs.CurrentScaledGeometryEvent
public import ChaosF.Section6.Proofs.CurrentReceiverSpeed
public import ChaosF.Section6.Proofs.CurrentWeightedScale
public import ChaosF.Section6.Proofs.CurrentImpulseScales
public import ChaosF.Section4.Proofs.TestedProb
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- The actual weighted current impulse event, with the original
likelihood probability and the manuscript's Nhq/r scale. -/
theorem current_weighted_hatted_event (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf K a A : ℝ) (hCf : 0≤ Cf) (hK : 1≤ K) (ha : 0< a) (m₁ : ℕ) :
    ∃ C : ℝ,0< C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ),
      N₀≤ N→ F.Setup L.I.a P Bs T pad Cf cf N→ L.Ok F Λ→ L.InnerL→
      charge N≤ L.I.h→ L.I.h≤ pad/2→ charge N≤ rCur L→ rCur L≤1→ rCur L=curSigR N→
      scTau N≤ pad/2→(2*((1+Cf)*logScale N^2)+1)*(N:ℝ)^(-10:ℝ)≤ rCur L→
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ],μ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a→
        ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>μ) G ∧
          ∀ Z∈G,
            currentFullImpulseCost (F:=F) L χ μ
              (currentCoarseAdj F (N:=N) L.I.a (A+4))
              (currentEncounter F L (7*scRf N) (logScale N^2) Cf)
              (fun z=>‖z.2‖≤ logScale N^2) m₁ (charge N/scRf N^2) Z≤
            C*logScale N^m*((N:ℝ)*L.I.h*charge N/rCur L) ∧
            ((currentRedEdges Z Finset.univ (currentCoarseAdj F (N:=N) L.I.a (A+4))
              (currentEncounter F L (7*scRf N) (logScale N^2) Cf)
              (fun z=>‖z.2‖≤logScale N^2) m₁).card:ℝ)*(charge N/scRf N^2)≤
              C*logScale N^m*((N:ℝ)*L.I.h) := by
  obtain ⟨C₁,hC₁,m,N₁,hWeighted⟩ := current_weighted_colour_event χ hχ P Bs T pad Cf cf (1+Cf) K hK
  obtain ⟨N₂,hN₂⟩ := polynomial_paid_by_confidence 26 1 one_pos
  obtain ⟨N₃,hN₃⟩ := polynomial_paid_by_confidence 11 1 one_pos
  let K₀ := 1+max 0 (2*Real.exp 1*16*K*coarseMassK Cf cf*(343+49*(1+Cf))*(1+64*K*coarseMassK Cf cf)+4*(a+3)*(2*m₁))
    +max 0 ((4*(a+3)+1)*(2*m₁))
  have hK₀ : 1≤ K₀ := by
    unfold K₀
    linarith [le_max_left 0 (2*Real.exp 1*16*K*coarseMassK Cf cf*(343+49*(1+Cf))*(1+64*K*coarseMassK Cf cf)+4*(a+3)*(2*m₁)),le_max_left 0 ((4*(a+3)+1)*(2*m₁):ℝ)]
  have hK₀0 := zero_le_one.trans hK₀
  let C := 8*(C₁*(1+Real.sqrt (6*(a+2))+6*(a+2))*K₀+32)+K₀
  have hC : 0< C := by unfold C; positivity
  refine ⟨C,hC,m+2,N₁+N₂+N₃,?_⟩
  intro F N L Λ hN hF hL hInner hqh hpad hqr hr₁ hrEq hpadτ hmesh μ hprob hμ
  let p := likelihoodScale N
  let q := charge N
  let r := rCur L
  let h := L.I.h
  let Bq := q/scRf N^2
  let W := K₀*logScale N^2*(N:ℝ)*h
  let B := K₀*logScale N^2*p*Bq
  let t := (a+2)*p
  let n : ℕ := ⌈t⌉₊
  let adj := currentCoarseAdj F (N:=N) L.I.a (A+4)
  let hit := currentEncounter F L (7*scRf N) (logScale N^2) Cf
  let fast := fun z : Phase=>‖z.2‖≤ logScale N^2
  let δ := ENNReal.ofReal ((N:ℝ)^(-10:ℝ))
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0< N by have := hF.two; omega)
  have hN₂' : (2:ℝ)≤ N := by exact_mod_cast hF.two
  have hN1 : 1≤(N:ℝ) := by linarith
  have hp : 1≤ p := Real.one_le_rpow hN1 (by norm_num [likelihoodScale,eta])
  have hL1 := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hL2 : 1≤ logScale N^2 := one_le_pow₀ hL1
  have hq : 0< q := inv_pos.mpr hNpos
  have hr : 0< r := hq.trans_le hqr
  have hh : 0< h := hq.trans_le hqh
  have hh1 : h≤1 := by unfold h; rw [hInner.1]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hBq : 0≤ Bq := by unfold Bq; positivity
  have ht : 1≤ t := by unfold t; nlinarith [mul_le_mul_of_nonneg_left hp (show 0≤ a+2 by linarith)]
  have hnt : t≤(n:ℝ) := Nat.le_ceil t
  have hn : 1≤ n := by exact_mod_cast ht.trans hnt
  have hn' : (n:ℝ)≤(a+3)*p := by
    have H := Nat.ceil_lt_add_one (zero_le_one.trans ht)
    unfold t at H
    linarith
  have hδ : δ≠0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hNpos _)).ne'
  have hδtop : δ≠⊤ := ENNReal.ofReal_ne_top
  obtain ⟨G,hG,hPr,hgeom⟩ := current_scaled_geometry_event L P Bs T pad Cf cf Λ hF hL hInner hpad μ K (a+3) (1+Cf)
    (zero_le_one.trans hK) (by linarith) (by positivity) hμ n m₁ hn hn' hr hr₁ hmesh
  have hAdj : MeasurableSet {p : Phase×Phase | adj p.1 p.2} :=
    current_coarse_adj_meas L.I.a (A+4) P Bs T pad Cf cf hF hpadτ
  have hHit : MeasurableSet {p : Phase×Phase | hit p.1 p.2} :=
    currentEncounter_meas L (7*scRf N) (logScale N^2) P Bs T pad Cf cf hF Λ hL hh hpad
  have hFast : MeasurableSet {z | fast z} := measurableSet_le measurable_snd.norm measurable_const
  have hgeom' (Z : Config N) (hZ : Z∈G) (c : Fin N→ Bool) :
      let E := currentRedEdges Z (currentRed c) adj hit fast m₁
      (E.card:ℝ)*Bq≤ W ∧
      (∀ u∈Icc L.I.a L.I.b,∀ y≥ r,∀ X : Pos,
        ((E.filter (fun e=>‖currentMarkPath F L (Z e.1) u-X‖≤ y)).card:ℝ)*Bq≤ W*y^3+B) ∧
      ∀ e∈E,∀ u∈Icc L.I.a L.I.b,∀ u'∈Icc L.I.a L.I.b,
        ‖currentMarkPath F L (Z e.1) u-currentMarkPath F L (Z e.1) u'‖≤(1+Cf)*logScale N^2*|u-u'| := by
    intro E
    have hspeed (i : Fin N) (hi : fast (Z i)) (u : ℝ) (hu : u∈Icc L.I.a L.I.b) (u' : ℝ) (hu' : u'∈Icc L.I.a L.I.b) :=
      current_receiver_speed L P Bs T pad Cf cf Λ hF hL hh1 (Z i) hi u hu u' hu'
    have H := hgeom Z hZ adj hit fast (fun z w=>current_coarse_adj_symm _ _ z w) (fun _ _ hx=>hx) hspeed c
    have hW : (2*Real.exp 1*16*K*coarseMassK Cf cf*(343+49*(1+Cf))*(1+64*K*coarseMassK Cf cf)+4*(a+3)*(2*m₁))*
        logScale N^2*((N:ℝ)*h)≤ W := by
      have H := le_max_right 0 (2*Real.exp 1*16*K*coarseMassK Cf cf*(343+49*(1+Cf))*(1+64*K*coarseMassK Cf cf)+4*(a+3)*(2*m₁))
      have hk : 2*Real.exp 1*16*K*coarseMassK Cf cf*(343+49*(1+Cf))*(1+64*K*coarseMassK Cf cf)+4*(a+3)*(2*m₁)≤ K₀ := by
        unfold K₀; linarith [le_max_left 0 ((4*(a+3)+1)*(2*m₁):ℝ)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sq_nonneg (logScale N))) (by positivity : 0≤(N:ℝ)*h)).trans_eq (show K₀*logScale N^2*((N:ℝ)*h)=W from by unfold W; ring)
    have hB : (4*(a+3)+1)*(2*m₁)*p*Bq≤ B := by
      have hk : (4*(a+3)+1)*(2*m₁)≤ K₀ := by
        unfold K₀
        linarith [le_max_right 0 ((4*(a+3)+1)*(2*m₁):ℝ),le_max_left 0
          (2*Real.exp 1*16*K*coarseMassK Cf cf*(343+49*(1+Cf))*(1+64*K*coarseMassK Cf cf)+4*(a+3)*(2*m₁))]
      calc
        _ = ((4*(a+3)+1)*(2*m₁))*(p*Bq) := by ring
        _ ≤ (K₀*logScale N^2)*(p*Bq) := mul_le_mul_of_nonneg_right (hk.trans (le_mul_of_one_le_right hK₀0 hL2)) (by positivity)
        _ = B := by unfold B; ring
    refine ⟨H.1.trans hW,fun u hu y hy X=>(H.2 u hu y hy X).trans
      (add_le_add (mul_le_mul_of_nonneg_right hW (pow_nonneg (hr.le.trans hy) 3)) hB),?_⟩
    intro e he
    exact hspeed e.1 (Finset.mem_filter.mp he).2.2.2.2.1
  have htail := hWeighted F N L Λ (by omega) hF hL hqh hh1 hqr hr₁ μ hμ adj hit fast m₁ Bq W B hBq (by unfold B; positivity)
    hAdj hHit hFast G hG hgeom' t ht δ hδ hδtop
  let Θ := C₁*logScale N^m*(W*Real.sqrt (q*h)+Real.sqrt (t*(q*h^2*W*(W+B/r)))+t*(q*h*(W+B/r^2)))
  let Mcap := (N:ℝ)^2*Bq*((N:ℝ)*(2*q*(16/r^2)*h))
  let U := 8*(Θ+Mcap*(N:ℝ)^(-10:ℝ))
  let Y := currentFullImpulseCost (F:=F) L χ μ adj hit fast m₁ Bq
  have hY := current_full_impulse_meas L χ hχ P Bs T pad Cf cf Λ hF hL hr μ adj hit fast m₁ Bq hAdj hHit hFast
  let G' := G∩{Z | Y Z≤ U}
  have hG' : MeasurableSet G' := hG.inter (measurableSet_le hY measurable_const)
  have hW0 : 0≤W := by unfold W; positivity
  have hB0 : 0≤B := by unfold B; have hp0 := zero_le_one.trans hp; positivity
  have ht0 : 0≤t := zero_le_one.trans ht
  have hLog : 0≤logScale N := zero_le_one.trans hL1
  have hTheta : 0≤Θ := by
    unfold Θ
    exact mul_nonneg (mul_nonneg hC₁.le (pow_nonneg hLog _))
      (add_nonneg (add_nonneg (mul_nonneg hW0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (mul_nonneg ht0 (mul_nonneg (mul_nonneg hq.le hh.le) (add_nonneg hW0 (div_nonneg hB0 (sq_nonneg r))))))
  have hM : 0≤ Mcap := by unfold Mcap; positivity
  have hU : 0≤ U := by unfold U; positivity
  have heq : ENNReal.ofReal U=8*(ENNReal.ofReal Θ+ENNReal.ofReal Mcap*δ) := by
    unfold U δ
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_add hTheta (by positivity),ENNReal.ofReal_mul hM]
    norm_num
  have htail' : (Measure.pi fun _ : Fin N=>μ) (G∩{Z | U< Y Z})≤ ENNReal.ofReal (2*Real.exp (-t))/δ := by
    refine (measure_mono ?_).trans htail
    rintro Z ⟨hZ,hlt⟩
    exact ⟨hZ,heq ▸ (ENNReal.ofReal_lt_ofReal_iff (hU.trans_lt hlt)).2 hlt⟩
  refine ⟨G',⟨hG',?_⟩,?_⟩
  · have hGc : G'ᶜ=Gᶜ∪(G∩{Z | U< Y Z}) := by ext Z; simp [G',not_le]; tauto
    rw [hGc,one_mul]
    refine (measure_union_le _ _).trans ?_
    have hPr₁ : (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
      refine hPr.trans ?_
      have hpoly := hN₂ N (by omega)
      have hpoly' : (N:ℝ)^26*Real.exp (-(n:ℝ))≤ Real.exp (-(a+1)*p) := by
        calc
          _ ≤ Real.exp p*Real.exp (-t) := mul_le_mul (by simpa using hpoly) (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
          _ = _ := by rw [←Real.exp_add]; unfold t; congr 1; ring
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hpoly'
    have hPr₂ : (Measure.pi fun _ : Fin N=>μ) (G∩{Z | U< Y Z})≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
      refine htail'.trans ?_
      rw [show δ=ENNReal.ofReal ((N:ℝ)^(-10:ℝ)) from rfl,←ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hNpos _)]
      apply ENNReal.ofReal_le_ofReal
      have hpoly := hN₃ N (by omega)
      have h11 : (2:ℝ)*(N:ℝ)^10≤(N:ℝ)^11 := by
        exact (mul_le_mul_of_nonneg_right hN₂' (by positivity : 0≤(N:ℝ)^10)).trans_eq (by ring)
      rw [Real.rpow_neg hNpos.le,div_inv_eq_mul]
      calc
        _ = (2*(N:ℝ)^10)*Real.exp (-t) := by
          rw [show (N:ℝ)^(10:ℝ)=(N:ℝ)^10 from by exact_mod_cast Real.rpow_natCast (N:ℝ) 10]
          ring
        _ ≤ Real.exp p*Real.exp (-t) := mul_le_mul_of_nonneg_right (h11.trans (by simpa using hpoly)) (by positivity)
        _ = _ := by rw [←Real.exp_add]; unfold t; congr 1; ring
    exact (add_le_add hPr₁ hPr₂).trans (confidence_two le_rfl hp)
  · intro Z hZ
    have H := hZ.2
    have hscale := current_weighted_scale N hF.two (K₀*logScale N^2) (a+2)
      (one_le_mul_of_one_le_of_one_le hK₀ hL2) (by linarith)
    rw [←hrEq,←hInner.1] at hscale
    have hΘ : Θ≤(C₁*(1+Real.sqrt (6*(a+2))+6*(a+2))*K₀)*logScale N^(m+2)*((N:ℝ)*h*q/r) := by
      unfold Θ
      have hP : 0≤logScale N := zero_le_one.trans hL1
      have he := mul_le_mul_of_nonneg_left hscale (show 0≤ C₁*logScale N^m by positivity)
      refine he.trans_eq ?_
      rw [pow_add]
      ring
    have hsmall := (current_impulse_scales N hF.two).2
    rw [←hrEq,←hInner.1] at hsmall
    have hMsmall : Mcap*(N:ℝ)^(-10:ℝ)≤32*logScale N^(m+2)*((N:ℝ)*h*q/r) := by
      refine hsmall.trans ?_
      have H : 1≤logScale N^(m+2) := one_le_pow₀ hL1
      exact (le_mul_of_one_le_left (show 0≤32*((N:ℝ)*h*q/r) by positivity) H).trans_eq (by ring)
    change Y Z≤U at H
    have hExtra : 0≤K₀*logScale N^(m+2)*((N:ℝ)*h*q/r) := by positivity
    refine ⟨H.trans (by unfold U C; nlinarith only [hΘ,hMsmall,hExtra]),?_⟩
    have Hcard := (hgeom' Z hZ.1 (fun _=>true)).1
    have hred : currentRed (fun _ : Fin N=>true)=Finset.univ := by ext i; simp [currentRed]
    rw [hred] at Hcard
    have hKc : K₀≤C := by unfold C; linarith [show 0≤8*(C₁*(1+Real.sqrt (6*(a+2))+6*(a+2))*K₀+32) by positivity]
    have hm2 : logScale N^2≤logScale N^(m+2) := pow_le_pow_right₀ hL1 (by omega)
    refine Hcard.trans ?_
    have HH := mul_le_mul_of_nonneg_right (mul_le_mul hKc hm2 (by positivity) (by positivity)) (show 0≤(N:ℝ)*h by positivity)
    exact (by unfold W; convert HH using 1 <;> ring)

end ChaosF.Proofs
