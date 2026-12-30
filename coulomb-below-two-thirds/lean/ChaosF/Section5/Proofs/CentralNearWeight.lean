module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CentralNearVisit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

noncomputable def centralNearWeight (Q : Piece) (E : Env) (N : ℕ) (A t H : ℝ) (x y : Phase) : ℝ :=
  if ‖x.1-y.1‖≤H then Q.I E N A t x y else 0

set_option maxHeartbeats 650000 in
/-- The rare shared-source position restriction is worth H³/(τ v²)
relative to the unrestricted conditional visit mass. -/
theorem central_near_weight (T pad Cf cf A : ℝ) (hA : 1≤A) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ t∈Icc 0 T,∀ (Bs : ℕ→ℝ) (Q : Piece),Q.Ok N Bs→Q.Central N→∀ H≥scH N,
        let W := centralNearWeight Q E N A t H
        (∀ x,∫ y,W x y ∂markLaw E.f t≤C*Q.r^2*H^3/Q.v^2) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  obtain ⟨B,u₀,hB,hu₀,hH⟩ := dns_two_time_mass T pad Cf cf
  obtain ⟨Ns,hNs⟩ := visit_tau_small (min (pad/2) u₀) (lt_min (by positivity) hu₀)
  let Cb := coarseMassK Cf cf
  have hCb : 0≤Cb := coarseMassK_nonneg Cf cf hCf.le
  let C := 1+Cb+2*(Cb+8*B)*A^3
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,Ns,?_⟩
  intro E hE hET N hNN hN t ht Bs Q hQ hcentral H hH' W z
  let h := scH N
  let τ := scTau N
  let r := Q.r
  let v := Q.v
  let v₀ := Q.v₀
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hτ1 : τ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hr : 0<r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨hell,_,_⟩ := ball_visit_central_scales hN hQ (central_radius hN hQ hcentral) hcentral
  obtain ⟨hv₀,hvv,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hv1 : v≤1 := hvτ.trans hτ1
  have hsmall := hNs N hNN
  have hτpad : τ≤pad/2 := hsmall.trans (min_le_left _ _)
  have hu : τ≤u₀ := hsmall.trans (min_le_right _ _)
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET],by linarith [ht.2,hET]⟩
  have hfuture : t+τ∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET],by linarith [ht.2,hET]⟩
  have H2 (s u : ℝ) (w : Phase) (y x : ℝ) (hs : s∈paddedWindow E.T pad) (hu : u∈paddedWindow E.T pad)
      (hsu : 0<u-s) (hsu' : u-s≤u₀) (hy : 0<y) (hx : 0<x) :
      CoulombCutoff.initialMeasure (E.f s) {w' | ‖w.1-w'.1‖≤y ∧ ‖(E.φ u s w).1-(E.φ u s w').1‖≤x}≤
        ENNReal.ofReal (B*min (min (y^3) (x^3)) (y^3*x^3/(u-s)^3)) := by
    exact hH E.f (hET ▸ hE.data) E.φ (hET ▸ hE.flow)
      (fun s hs u hu=>im_map (hET ▸ hE.data) (hET ▸ hE.flow) hu hs)
      s (hET ▸ hs) u (hET ▸ hu) hsu hsu' w y x hy hx
  let μ := markLaw E.f t
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  let X := fun w : Phase=>if ‖z.1-w.1‖≤H then (1:ℝ) else 0
  let V := fun w : Phase=>∫ u in v₀..v,if im_R E.φ t z w (t+u)≤A*r then (1:ℝ) else 0
  obtain ⟨hX,hXV,hVi⟩ := central_near_hit_mean hE hB.le H2 htW hfuture hh hu hQ.lag hvτ hH' hr hA z
  have hm : Q.m N/N=τ*r^2 := by unfold Piece.m τ r; field_simp
  have hVisit (w : Phase) : Q.I E N A t z w≤τ*r^2+2/r*V w := by
    unfold Piece.I
    rw [hm]
    have hi : (∫ u in Q.v₀..Q.v,if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t w).1‖≤A*Q.r then
      Q.ell+min 1 (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t w).2‖) else 0)≤2*V w := by
      unfold V
      rw [intervalIntegral.integral_of_le hvv,intervalIntegral.integral_of_le hvv,←integral_const_mul]
      apply integral_mono_of_nonneg
      · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun u _=>by
          change 0≤(if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t w).1‖≤A*Q.r then
            Q.ell+min 1 (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t w).2‖) else 0)
          split; exact add_nonneg hell.le (le_min zero_le_one (by positivity)); exact le_rfl)
      · exact (hVi w).const_mul _
      · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun u _=>by
          change (if im_R E.φ t z w (t+u)≤A*r then Q.ell+min 1 (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t w).2‖) else 0)≤2*(if im_R E.φ t z w (t+u)≤A*r then (1:ℝ) else 0)
          split <;> simp only [mul_one,mul_zero]
          · linarith [show Q.ell≤1 from min_le_left _ _,min_le_left (1:ℝ) (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t w).2‖)]
          · exact le_rfl)
    exact add_le_add_right (by have hh := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hr.le); convert hh using 1 <;> ring) _
  -- The actual restricted kernel is bounded by a measurable integrable
  -- majorant. We use the clamped time representation solely for this.
  let cv := fun u : ℝ=>max v₀ (min u v)
  have hcv : Continuous cv := continuous_const.max (continuous_id.min continuous_const)
  have hvw (u : ℝ) : t+cv u∈paddedWindow E.T pad :=
    (ordConnected_Ioo).out htW hfuture ⟨by dsimp [cv]; linarith [le_max_left v₀ (min u v)],by dsimp [cv]; linarith [max_le hvv (min_le_right u v)]⟩
  let F := fun u w=>if im_R E.φ t z w (t+cv u)≤A*r then (1:ℝ) else 0
  have hFm : Measurable (Function.uncurry F) := by
    have h₁ : Continuous (fun p : ℝ×Phase=>E.φ (t+cv p.1) t z) :=
      hE.flow.joint_continuous.comp_continuous (((continuous_const.add hcv).comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_const)) (fun p=>⟨hvw _,htW,mem_univ _⟩)
    have h₂ : Continuous (fun p : ℝ×Phase=>E.φ (t+cv p.1) t p.2) :=
      hE.flow.joint_continuous.comp_continuous (((continuous_const.add hcv).comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)) (fun p=>⟨hvw _,htW,mem_univ _⟩)
    exact measurable_const.piecewise (measurableSet_le (h₁.fst.sub h₂.fst).norm.measurable measurable_const) measurable_const
  have hFb (u : ℝ) (w : Phase) : 0≤F u w ∧ F u w≤1 := by unfold F; split <;> norm_num
  have heV : V=(fun w=>∫ u in Ioc v₀ v,F u w) := by
    funext w
    unfold V
    rw [intervalIntegral.integral_of_le hvv]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu=>by dsimp [F]; rw [show cv u=u by unfold cv; rw [min_eq_left hu.2,max_eq_right hu.1.le]]
  obtain ⟨hVm,hVn,hVb,_⟩ := central_time_integral_facts hvv F 1 zero_le_one hFm hFb
  rw [←heV] at hVm
  have hVb' (w : Phase) : 0≤V w ∧ V w≤v-v₀ := by rw [heV]; exact ⟨hVn w,by simpa only [one_mul] using hVb w⟩
  have hXm : Measurable X := measurable_const.piecewise (measurableSet_le ((continuous_const.sub continuous_fst).norm.measurable) measurable_const) measurable_const
  have hXn (w : Phase) : 0≤X w ∧ X w≤1 := by unfold X; split <;> norm_num
  have hXi := visit_integrable_bounded μ X hXm 1 hXn
  have hXVi := visit_integrable_bounded μ (fun w=>X w*V w) (hXm.mul hVm) (v-v₀)
    (fun w=>⟨mul_nonneg (hXn w).1 (hVb' w).1,(mul_le_of_le_one_left (hVb' w).1 (hXn w).2).trans (hVb' w).2⟩)
  have hWn (w : Phase) : 0≤W z w := by
    unfold W centralNearWeight
    split
    · unfold Piece.I
      rw [hm]
      exact add_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hr.le) (intervalIntegral.integral_nonneg hvv fun u _=>by
        split; exact add_nonneg hell.le (le_min zero_le_one (by positivity)); exact le_rfl))
    · exact le_rfl
  have hWb (w : Phase) : W z w≤τ*r^2*X w+2/r*(X w*V w) := by
    unfold W centralNearWeight X
    split
    · simpa only [mul_one,one_mul] using hVisit w
    · simp
  have hmean : (∫ w,W z w ∂μ)≤τ*r^2*(∫ w,X w ∂μ)+2/r*(∫ w,X w*V w ∂μ) := by
    calc
      _ ≤ ∫ w,τ*r^2*X w+2/r*(X w*V w) ∂μ := integral_mono_of_nonneg (ae_of_all _ hWn)
        ((hXi.const_mul _).add (hXVi.const_mul _)) (ae_of_all _ hWb)
      _ = _ := by
        have he : (∫ w,τ*r^2*X w+2/r*(X w*V w) ∂μ)=(∫ w,τ*r^2*X w ∂μ)+∫ w,2/r*(X w*V w) ∂μ :=
          integral_add (hXi.const_mul _) (hXVi.const_mul _)
        rw [he,integral_const_mul,integral_const_mul]
  refine hmean.trans ((add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
    (mul_le_mul_of_nonneg_left hXV (by positivity))).trans ?_)
  have h₁ : τ*r^2*(Cb*H^3)≤Cb*r^2*H^3/v^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have he : τ*v^2≤1 := (mul_le_mul hτ1 (pow_le_one₀ hv.le hv1) (sq_nonneg v) zero_le_one).trans_eq (by ring)
    have hH0 : 0≤H := hh.le.trans hH'
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0≤Cb*r^2*H^3 by positivity)]
  have h₂ : 2/r*((Cb+8*B)*A^3*r^3*H^3/v^2)=2*(Cb+8*B)*A^3*r^2*H^3/v^2 := by field_simp
  rw [h₂]
  have hH0 : 0≤H := hh.le.trans hH'
  change τ*r^2*(Cb*H^3)+2*(Cb+8*B)*A^3*r^2*H^3/v^2≤C*r^2*H^3/v^2
  calc
    _ ≤ Cb*r^2*H^3/v^2+2*(Cb+8*B)*A^3*r^2*H^3/v^2 := add_le_add h₁ le_rfl
    _ = (Cb+2*(Cb+8*B)*A^3)*r^2*H^3/v^2 := by ring
    _ ≤ _ := by
      gcongr
      dsimp [C]
      linarith

end ChaosF.Proofs
