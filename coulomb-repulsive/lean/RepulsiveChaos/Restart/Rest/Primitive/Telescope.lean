module
public import RepulsiveChaos.Restart.Rest.Primitive.Mesh
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- Generic finite-list version of the triangle inequality. -/
theorem list_sum_error {α : Type*} (l : List α) (F G H : α→ℝ) (cap : ℝ)
    (h : ∀ x∈l,|F x-G x-H x|≤cap) :
    |(l.map F).sum-(l.map G).sum-(l.map H).sum|≤(l.length:ℝ)*cap := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (List.mem_cons_self)
    have h2 := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have he : F x+(l.map F).sum-(G x+(l.map G).sum)-(H x+(l.map H).sum)=
        (F x-G x-H x)+((l.map F).sum-(l.map G).sum-(l.map H).sum) := by ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Sum the reference-step endpoint errors against a single canonical
primitive function at mesh times. There is no cost for changing the
canonical function at intermediate endpoints: it telescopes exactly. -/
theorem telescope_step_errors (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1≤N)
    (t : ℝ) (ht₀ : 0≤t) (F : ℝ→ℝ) (hF : IntegrableOn F (Icc 0 t))
    (large : ℝ×ℝ→ℝ) (Pa : ℝ→ℝ) (cap endcap : ℝ)
    (hP0 : |Pa 0|≤endcap) (hPt : |Pa t|≤endcap)
    (hStep : ∀ ab∈shortIntervals tuning N t,
      |(∫ u in Icc ab.1 ab.2,F u)-large ab-(Pa ab.1-Pa ab.2)|≤cap) :
    |(∫ u in Icc 0 t,F u)-((shortIntervals tuning N t).map large).sum|≤
      ((shortIntervals tuning N t).length:ℝ)*cap+2*endcap := by
  let l := shortIntervals tuning N t
  have hsum := list_sum_error l (fun ab=>∫ u in Icc ab.1 ab.2,F u) large
    (fun ab=>Pa ab.1-Pa ab.2) cap hStep
  have htel : (l.map (fun ab=>Pa ab.1-Pa ab.2)).sum=Pa 0-Pa t := by
    have h := (shortIntervals_facts tuning ht N hN t ht₀).2.2 (fun u=> -Pa u)
    simpa only [neg_sub_neg] using h
  rw [shortIntervals_integral_sum tuning ht N hN t ht₀ F hF]
  change |((l.map (fun ab=>∫ u in Icc ab.1 ab.2,F u)).sum)-(l.map large).sum|≤_
  -- the endpoint contribution is bounded independently of the intermediate lists
  have hsum' : |((l.map (fun ab=>∫ u in Icc ab.1 ab.2,F u)).sum)-(l.map large).sum-
      (Pa 0-Pa t)|≤(l.length:ℝ)*cap := by simpa only [htel] using hsum
  rw [show ((l.map (fun ab=>∫ u in Icc ab.1 ab.2,F u)).sum)-(l.map large).sum=
      (((l.map (fun ab=>∫ u in Icc ab.1 ab.2,F u)).sum)-(l.map large).sum-(Pa 0-Pa t))+(Pa 0-Pa t) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hsum' ((abs_sub _ _).trans (add_le_add hP0 hPt))).trans_eq (by ring))

/-- Strict scale margin R/(pD)=N^(-δ/8). -/
theorem inner_radius_scale (δ : ℝ) (N : ℕ) (hN : 1≤N) :
    radiusR δ N=likelihoodScale δ N*spacingD N*(N:ℝ)^(-δ/8) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold radiusR likelihoodScale spacingD
  rw [← Real.rpow_add hn,← Real.rpow_add hn]
  congr 1;ring

/-- Combine all per-step costs, then absorb the logarithmic factor after
summing over O(D⁻¹) steps. Only the minimum of strict gains matters. -/
theorem inner_total_arith (δ γr γb γs γc C Cr M : ℝ) (K : ℕ)
    (hδ : 0<δ) (hγr : 0<γr) (hγb : 0<γb) (hγs : 0<γs) (hγc : 0<γc)
    (hC : 0<C) (hCr : 0≤Cr) (hM : 0<M) :
    ∃ γ : ℝ,0<γ ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
    let p := likelihoodScale δ N
    let D := spacingD N
    let L := logScale N
    let r := radiusR δ N
    let cap := p*D*(N:ℝ)^(-γr)+p*D*(N:ℝ)^(-γb)+p*D*(N:ℝ)^(-γs)+
      C*L^K*r+Cr*p*D*r+2*C*L^K*p*D*(N:ℝ)^(-γc)
    M/D*cap+2*p*(N:ℝ)^(-γc)≤p*(N:ℝ)^(-γ) := by
  let g := min γr (min γb (min γs (min γc (δ/8))))
  have hg : 0<g := lt_min hγr (lt_min hγb (lt_min hγs (lt_min hγc (by positivity))))
  let B := M*(3+3*C+Cr)+2
  have hB : 0<B := by unfold B;positivity
  obtain ⟨N₀,hN₀⟩ := polylog_le_rpow (g/2) B (by positivity) K hB.le
  refine ⟨g/2,by positivity,N₀,?_⟩
  intro N hN hN2 p D L r cap
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD : 0<D := spacingD_pos (by omega)
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  have hL : 1≤L := StepRest.step_logScale_one_le hN2
  have hLK : 1≤L^K := one_le_pow₀ hL
  let q := (N:ℝ)^(-g)
  have hq : 0≤q := by unfold q;positivity
  have hgr : g≤γr := min_le_left _ _
  have hgb : g≤γb := (min_le_right _ _).trans (min_le_left _ _)
  have hgs : g≤γs := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgc : g≤γc := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hgδ : g≤δ/8 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr : (N:ℝ)^(-γr)≤q := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hgr)
  have hb : (N:ℝ)^(-γb)≤q := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hgb)
  have hs : (N:ℝ)^(-γs)≤q := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hgs)
  have hc : (N:ℝ)^(-γc)≤q := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hgc)
  have hr' : r≤p*D*q := by
    change radiusR δ N≤p*D*q
    rw [inner_radius_scale δ N (by omega)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -δ/8≤ -g)) (by positivity)
  have hr'' : r≤q := by
    unfold r radiusR
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hcap : cap≤(3+3*C+Cr)*L^K*p*D*q := by
    unfold cap
    have h1 := mul_le_mul_of_nonneg_left hr (show 0≤p*D by positivity)
    have h2 := mul_le_mul_of_nonneg_left hb (show 0≤p*D by positivity)
    have h3 := mul_le_mul_of_nonneg_left hs (show 0≤p*D by positivity)
    have h4 := mul_le_mul_of_nonneg_left hr' (show 0≤C*L^K by positivity)
    have h5 := mul_le_mul_of_nonneg_left hr'' (show 0≤Cr*p*D by positivity)
    have h6 := mul_le_mul_of_nonneg_left hc (show 0≤2*C*L^K*p*D by positivity)
    have h7 := mul_le_mul_of_nonneg_right hLK (show 0≤(3+Cr)*p*D*q by positivity)
    nlinarith only [h1,h2,h3,h4,h5,h6,h7]
  have h1 := mul_le_mul_of_nonneg_left hcap (show 0≤M/D by positivity)
  have h2 := mul_le_mul_of_nonneg_left hc (show 0≤2*p by positivity)
  have h3 := mul_le_mul_of_nonneg_right hLK (show 0≤2*p*q by positivity)
  have hbound : M/D*cap+2*p*(N:ℝ)^(-γc)≤B*L^K*p*q := by
    have he : M/D*((3+3*C+Cr)*L^K*p*D*q)=M*(3+3*C+Cr)*L^K*p*q := by field_simp [hD.ne']
    rw [he] at h1
    unfold B
    nlinarith only [h1,h2,h3]
  refine hbound.trans ?_
  have h := mul_le_mul_of_nonneg_right (hN₀ N hN) (show 0≤p*q by positivity)
  change B*L^K*(p*q)≤(N:ℝ)^(g/2)*(p*q) at h
  have he : (N:ℝ)^(g/2)*(p*q)=p*(N:ℝ)^(-(g/2)) := by
    unfold q
    rw [show (N:ℝ)^(g/2)*(p*(N:ℝ)^(-g))=p*((N:ℝ)^(g/2)*(N:ℝ)^(-g)) by ring,← Real.rpow_add hn]
    congr 1;congr 1;ring
  rw [he] at h
  simpa only [mul_assoc] using h

end RepulsiveChaos.RestartRest
