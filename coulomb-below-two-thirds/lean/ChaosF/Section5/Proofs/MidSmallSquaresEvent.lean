module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.MidSquareRows
public import ChaosF.Section5.Proofs.CoefEnvelopeEvent
public import ChaosF.Section5.Proofs.CentralEdgeFinalHelpers

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset MeasureTheory Classical
open scoped ENNReal

/-- The small square test is absolute, uniform over subsequent colour
classes and over clipping functions. The row test is normalised by
tStar², whose conditional expectation fits the omit_rows budget. -/
theorem mid_small_squares_event (T pad Cf cf a CM : ℝ) (hp : 0<pad) (hCf : 0<Cf) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→∀ t∈Icc 0 T,
      let U := coefEnvelope E N Cf CM t
      let F := fun x y=>min ((U x y)^2) ((tStar N)^2)
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t N) G ∧ ∀ w∈G,
        ∃ D : Finset (Fin N),(D.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          (∀ i∉D,∑ j∈univ.erase i,F (w i) (w j)≤C*logScale N^m*(tStar N)^2) ∧
          ∑ i∈Dᶜ,∑ j∈univ.erase i,F (w i) (w j)≤C*logScale N^m*scH N := by
  obtain ⟨C₀,hC₀,Nm,hM⟩ := coef_abs_moment T pad Cf cf hp hCf
  let B := (max 1 CM)^2*C₀
  have hB : 0<B := by unfold B; positivity
  obtain ⟨Na,hNa⟩ := coef_large_absorb B 0 hB.le le_rfl
  obtain ⟨Cr,hCr,k,Nr,hR⟩ := coef_row_event (a+1) (by positivity)
  let C := 1+2*Cr+2*Real.exp 1*B+12*(a+4)*Cr
  let m := k+3
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,m,Nm+Na+Nr,?_⟩
  intro E hE hET N hNN hN t ht U F
  let μ := markLaw E.f t
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET],by linarith [ht.2,hET]⟩
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp0 : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hprob : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have htS := (coef_large_scales N hN).1
  let s := (tStar N)^2
  let L := logScale N
  let M := B*L^3*charge N^2*scH N
  have hs : 0<s := sq_pos_of_pos htS
  have hL : 1≤L := mid_logScale_one_le N hN
  have hM0 : 0≤M := by unfold M charge; positivity
  obtain ⟨hpad,hUm,hUs,hmean⟩ := hM E hE hET N (by omega) hN t ht
  have hUmeas : Measurable (Function.uncurry U) := measurable_const.mul hUm
  have hFmeas : Measurable (Function.uncurry F) := (hUmeas.pow_const 2).min measurable_const
  have hFb (x y : Phase) : 0≤F x y ∧ F x y≤s := ⟨le_min (sq_nonneg _) hs.le,min_le_right _ _⟩
  have hFsym (x y : Phase) : F x y=F y x := by unfold F U coefEnvelope; rw [(hUs x y).2]
  have hFmean (x : Phase) : ∫ y,F x y ∂μ≤M := by
    have hUmx := hUm.comp (measurable_const.prodMk measurable_id : Measurable (fun y : Phase=>(x,y)))
    have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
    have hpast : t-scH N∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET],by linarith [ht.2,hET]⟩
    let R := charge N*(2/(E.ε N)^2*scH N)+2*Cf*charge N*scH N
    have hi : Integrable (fun y=>coefAbsImpulse E N Cf (scH N) t x y) μ :=
      visit_integrable_bounded μ _ hUmx R (fun y=>coef_abs_bound hE hε hh htW hpast x y)
    have hi2 : Integrable (fun y=>coefAbsImpulse E N Cf (scH N) t x y^2) μ :=
      visit_integrable_bounded μ _ (hUmx.pow_const 2) (R^2) (fun y=>⟨sq_nonneg _,
        pow_le_pow_left₀ (hUs x y).1 (coef_abs_bound hE hε hh htW hpast x y).2 2⟩)
    calc
      _ ≤ ∫ y,(max 1 CM)^2*coefAbsImpulse E N Cf (scH N) t x y^2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun y=>(hFb x y).1) (hi2.const_mul _)
          (ae_of_all _ fun y=> (min_le_left _ _).trans_eq (by unfold U coefEnvelope; ring))
      _ = (max 1 CM)^2*(∫ y,coefAbsImpulse E N Cf (scH N) t x y^2 ∂μ) := integral_const_mul _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hmean x) (sq_nonneg _)).trans_eq (by unfold M B L; ring)
  have hNorm : (N:ℝ)*M≤s := by
    -- The actual equality N q=1 is used before the row estimate.
    unfold M s L
    have he : (N:ℝ)*charge N^2=charge N := by unfold charge; field_simp
    have h' : B*logScale N^3*(charge N*scH N)≤(tStar N)^2 := by
      have he' : B*logScale N^3*(charge N*scH N/(tStar N)^2)=B*logScale N^3*(charge N*scH N)/(tStar N)^2 := by ring
      have h := (hNa N (by omega) hN).1
      rw [he'] at h
      exact (div_le_one (sq_pos_of_pos htS)).mp h
    calc _ = B*logScale N^3*((N:ℝ)*charge N^2)*scH N := by ring
         _ = B*logScale N^3*(charge N*scH N) := by rw [he]; ring
         _ ≤ _ := h'
  let H := fun x y=>F x y/s
  obtain ⟨Gr,hGr,hGrw⟩ := hR N (by omega) hN μ H (hFmeas.div_const _)
    (fun x y=>⟨div_nonneg (hFb x y).1 hs.le,(div_le_one hs).mpr (hFb x y).2⟩)
    (fun x=>by unfold H; rw [integral_div,←mul_div_assoc]; exact (div_le_one hs).mpr ((mul_le_mul_of_nonneg_left (hFmean x) hn.le).trans hNorm))
  obtain ⟨n,hnn,hnB,hconf⟩ := future_bin_confidence a ha N hN
  obtain ⟨Gt,hGtm,hGtp,hGtw⟩ := coef_pair_budget μ F s M hs.le hM0 hFmeas hFb hFmean N n hnn
  have hGt : SampleGood (a+1) 1 (productLaw E.f t N) Gt := by
    refine ⟨hGtm,?_⟩
    rw [one_mul]
    exact hGtp.trans ((show ENNReal.ofReal (Real.exp (-(n:ℝ)))≤4*ENNReal.ofReal (Real.exp (-(n:ℝ))) by
      calc _ = 1*ENNReal.ofReal (Real.exp (-(n:ℝ))) := by simp
           _ ≤ _ := by gcongr; norm_num).trans hconf)
  have hGr' : SampleGood (a+1) 1 (productLaw E.f t N) Gr := by
    refine ⟨hGr.1,hGr.2.trans ?_⟩
    simp only [one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  refine ⟨Gr∩Gt,central_sample_inter le_rfl hprob hGr' hGt,?_⟩
  intro w hw
  obtain ⟨D₀,hD₀,hrow⟩ := hGrw w hw.1
  let K := Cr*L^k*s
  have hK : 0<K := by unfold K; positivity
  have hrow' (i : Fin N) : (∑ j∈univ.filter (fun j=>j≠i ∧ j∉D₀),F (w i) (w j))≤K := by
    have h := mul_le_mul_of_nonneg_right (hrow i) hs.le
    unfold H at h
    rw [←sum_div,div_mul_cancel₀ _ hs.ne'] at h
    exact h
  obtain ⟨D,_,hD,hrowD,hTot⟩ := mid_square_rows F w (fun x y=>(hFb x y).1) hFsym D₀ K ((N:ℝ)^2*M) hK hrow' n (hGtw w hw.2)
  have hCl : 2*Cr*L^k≤C*L^m := by
    exact (mul_le_mul_of_nonneg_right (by unfold C; nlinarith only [show 0≤2*Real.exp 1*B by positivity,show 0≤12*(a+4)*Cr by positivity]) (by positivity : 0≤L^k)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show k≤m by unfold m; omega)) hC.le)
  refine ⟨D,hD.trans (by
    have h := mul_le_mul_of_nonneg_left hD₀ (show 0≤(2:ℝ) by norm_num)
    exact (h.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hCl hp0.le)),?_,?_⟩
  · intro i hi; exact (hrowD i hi).trans ((by unfold K; ring : 2*K=(2*Cr*L^k)*s).trans_le (mul_le_mul_of_nonneg_right hCl hs.le))
  · have hM' : (N:ℝ)^2*M=B*L^3*scH N := by unfold M charge; field_simp
    have hs' : likelihoodScale N*s≤scH N := by simpa [s,mul_comm] using (le_div_iff₀ hp0).mp (coef_tStar_cap N hN)
    have hterm : 12*(n:ℝ)*K≤12*(a+4)*Cr*L^m*scH N := by
      calc
        _ ≤ 12*((a+4)*likelihoodScale N)*(Cr*L^k*s) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnB (by norm_num)) hK.le
        _ = 12*(a+4)*Cr*L^k*(likelihoodScale N*s) := by ring
        _ ≤ 12*(a+4)*Cr*L^k*scH N := mul_le_mul_of_nonneg_left hs' (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show k≤m by unfold m; omega)) (show 0≤12*(a+4)*Cr by positivity)) hh.le
    have hterm' : 2*Real.exp 1*((N:ℝ)^2*M)≤2*Real.exp 1*B*L^m*scH N := by
      rw [hM']
      calc
        _ = (2*Real.exp 1*B)*L^3*scH N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 3≤m by unfold m; omega)) (show 0≤2*Real.exp 1*B by positivity)) hh.le
    refine hTot.trans ((add_le_add hterm' hterm).trans ?_)
    unfold C
    nlinarith only [show 0≤L^m*scH N by positivity,mul_nonneg (show 0≤2*Cr by positivity) (show 0≤L^m*scH N by positivity)]

end ChaosF.Proofs
