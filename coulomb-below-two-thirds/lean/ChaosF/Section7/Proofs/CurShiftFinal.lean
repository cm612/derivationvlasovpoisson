module
public import ChaosF.Section7.Proofs.CurShiftSample
public import ChaosF.Section7.Proofs.CurShiftLaunchScales
public import ChaosF.Section7.Proofs.CurShiftDensityBounds
public import ChaosF.Section7.Proofs.CurShiftGoodAssembly
public import ChaosF.Section7.Proofs.CurShiftAllEvents
public import ChaosF.Section7.Proofs.CurReceiverRoot
public import ChaosF.Section6.Proofs.CoarseTests
public import ChaosF.Section7.Proofs.PthWorkFine
public import ChaosF.Section7.Proofs.PthUnclipped

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical Filter
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

/-- Common polylogarithmic constant absorbs finitely many powers. -/
private theorem cur_log_dom {N : ℕ} (hN : 2≤N) (C H : ℝ) (m k : ℕ)
    (hC : 0≤C) (hCH : C≤H) (hm : m≤k) : C*logScale N^m≤H*logScale N^k := by
  have hlog := st_logScale_one hN
  exact mul_le_mul hCH (pow_le_pow_right₀ hlog hm) (by positivity) (hC.trans hCH)

set_option maxHeartbeats 800000 in
/-- Part F, current step: the ordered absolute comparison with
multiplier removal, on the exact two-stage launch law. -/
theorem cur_shift_proof (P : Prof) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ→ℝ) (T pad Cf cf a : ℝ) (ha : 0<a) (Cl : ℝ) (ml : ℕ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F (Cl*logScale N^ml)→L.InnerL→
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ;
      ∀ S₀ : Finset (Fin N),L.I.Prices F.E false (Cl*logScale N^ml) S₀ Z→∀ S⊆S₀,
      (∀ i∈S,∀ k,k∉S₀→∀ u∈Icc L.I.a L.I.b,dPlus L.I.h N≤‖(F.rel L.I.a Z i k u).1‖)→
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          ∑ i∈S\O,∑ j∈(S\O).erase i,|F.mult L.I.a Z i j*F.work L.I.a Z (Icc L.I.a L.I.b) i j-
            F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j|≤tiny L c := by
  by_cases hp : 0<pad
  swap
  · exact ⟨1,1,by norm_num,by norm_num,0,0,fun F N L _ hF=>False.elim (hp hF.env.data.pad_pos)⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,1,by norm_num,by norm_num,0,0,fun F N L _ hF=>False.elim (hCf hF.env.data.C_pos)⟩
  obtain ⟨LipR,hLipR,hLip⟩ := pair_radial_cutoff_lip hχ
  let Lip : ℝ≥0 := ⟨LipR,hLipR.le⟩
  have hLip' : LipschitzWith Lip χ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (χ x) (χ y)≤LipR*dist x y
    simpa only [Real.dist_eq,Real.norm_eq_abs] using hLip x y
  obtain ⟨A,hA,hAk⟩ := pth_work_fine hχ Bs pad Cf cf
  obtain ⟨D,Dh,hD,hDh,N_d,h_d⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  obtain ⟨Cm,hCm,hmass⟩ := cur_shift_mean_scales Bs Cf cf D Dh hCf hD.le hDh.le
  obtain ⟨m₀,hcoarse⟩ := coarse_tests_proof P hP Bs T pad Cf cf 20 le_rfl
  obtain ⟨Cc,hCc,mc,N_c,h_c⟩ := hcoarse m₀ le_rfl (2*a+2) (by positivity)
  obtain ⟨Cr,hCr,mr,N_r,h_r⟩ := cur_receivers_proof P hP χ hχ Bs T pad Cf cf (2*a+2) (by positivity) Cl ml
  obtain ⟨N_f,h_f⟩ := cur_shift_frozen_small Cr mr
  obtain ⟨N_s,h_s⟩ := cur_shift_launch_scales Cf pad hp Bs
  obtain ⟨N_cl,h_cl⟩ := pth_clip_small Cc mc Bs
  let K := 1+|Cl|+Cc+Cr+Cm+(2*a+103)
  let k := mc+mr+ml+3
  let m := 3*k+1
  let Cstar := 40000*(1+896*A*Cf*(1+2*Cf+256*(64+4*(Lip:ℝ)))+448*(2+max 0 (Bs 0))*Cf)
  let c := 3135*eta/2
  have hK : 1≤K := by unfold K; linarith [abs_nonneg Cl]
  have hc : 0<c := by norm_num [c,eta]
  let C := 2*K+3840000*K^3
  have hC : 0<C := by unfold C; positivity [show 0<K by linarith]
  obtain ⟨N_a,h_a⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small (128*Cstar*K^3) c 1 m hc (by norm_num))
  refine ⟨C,c,hC,hc,m,N_d+N_c+N_r+N_f+N_s+N_cl+N_a,?_⟩
  intro F N L hN hF hL hI
  have hN₂ := hF.two
  have hP' : F.P.Ok := hF.prof.symm ▸ hP
  obtain ⟨hN₃,hε0,hερ,hexp,hsmall,hsv,hs,hρ,hspace,hτ,hpad,hsmallτ,hRτ,hGτ,hf,hy,hu,hlogp,hscales⟩ :=
    h_s N (by omega) F.E.β hF.env.beta
  obtain ⟨hr,hr1,hrd,hRr,hεr,hhR,hv,hh,hh1⟩ := hscales L hI
  have hε : 0<F.E.ε N := hε0
  have hεr' : F.E.ε N≤rCur L/16 := hεr
  have hερ' : F.E.ε N≤scRho N := hερ
  have hRr' : scRf N≤rCur L/16 := by linarith
  obtain ⟨hhat,hprob,hhatD,hdom,hdens,hunit,hunitLaw⟩ := h_d F N L.I.a (by omega) hF
  obtain ⟨G,hG,hGood⟩ := h_c F N L.I.a (by omega) hF (markLaw F.E.f L.I.a) (Or.inr rfl)
  obtain ⟨Gh,hGh,hRec⟩ := h_r F N L (by omega) hF hL hI
  obtain ⟨_,_,hBR,hBV⟩ := h_f N (by omega) hN₂ L hI
  let B := Cr*logScale N^mr*dCur L
  have hBR' : 2*B≤scRf N := by unfold B; linarith
  have hBV' : 2*B≤L.I.h*scBf N/8 := by unfold B; linarith
  let H := K*logScale N^k
  let U := logScale N^2
  let n := ⌈(2*(a+1)+100)*likelihoodScale N⌉₊
  have hlog := st_logScale_one hN₂
  have hH : 1≤H := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hlog)
  have hU : 0<U := by unfold U; positivity
  have hΛ : max 0 (Cl*logScale N^ml)≤H := by
    have H' := cur_log_dom hN₂ |Cl| K ml k (abs_nonneg _) (by unfold K; linarith [abs_nonneg Cl]) (by unfold k; omega)
    exact max_le (by linarith) ((mul_le_mul_of_nonneg_right (le_abs_self Cl) (by positivity)).trans H')
  have hCcH := cur_log_dom hN₂ Cc K mc k hCc.le (by unfold K; linarith [abs_nonneg Cl]) (by unfold k; omega)
  have hCrH := cur_log_dom hN₂ Cr K mr k hCr.le (by unfold K; linarith [abs_nonneg Cl]) (by unfold k; omega)
  have hCmH := cur_log_dom hN₂ Cm K 3 k hCm.le (by unfold K; linarith [abs_nonneg Cl]) (by unfold k; omega)
  have hnH : (n:ℝ)≤H*likelihoodScale N := by
    obtain ⟨_,hn,_⟩ := cur_shift_confidence_scale hN₂ (a+1) (by positivity) hlogp 0 (by simp; positivity)
    have hK' : 2*(a+1)+101≤K := by unfold K; linarith [abs_nonneg Cl]
    have hKH : K≤H := by unfold H; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlog)
    exact hn.trans (mul_le_mul_of_nonneg_right (hK'.trans hKH) (by unfold likelihoodScale; positivity))
  obtain ⟨J,hJ,hJp,hJtest⟩ := cur_shift_all_events L P Bs T pad Cf cf _ hF hL hI hN₃ hP χ hχ hε
    hr hr1 hεr' hRr' hpad hsmallτ hRτ hGτ hexp hsmall hτ hsv (by linarith) hspace hρ B U hh hBR' hBV'
    D Dh hD.le hDh.le hU hhat hprob hhatD hdom hdens hunit (a+1) (by positivity) hlogp
  have hJp' : curJointLaw F N L.I.a Jᶜ≤ENNReal.ofReal (Real.exp (-(2*a+2)*likelihoodScale N)) := by
    refine hJp.trans_eq ?_; congr 2; ring
  apply cur_shift_good_assembly L.I.a a ha P hP Bs T pad Cf cf hF hhat hprob hhatD hunitLaw G Gh hG hGh J hJ hJp'
  intro Zh ξ hZG hZhG hJ' hξ
  let Z := shift Zh ξ
  obtain ⟨_,S_c,_,hSc⟩ := hGood Z hZG
  obtain ⟨O_r,hOr,hRgood⟩ := hRec Zh hZhG
  let O₀ := S_cᶜ∪O_r
  have hO₀ : (O₀.card:ℝ)≤2*H*likelihoodScale N := by
    have H' : (O₀.card:ℝ)≤(S_cᶜ.card:ℝ)+O_r.card := by exact_mod_cast Finset.card_union_le _ _
    have hc' := hSc.missing.trans (mul_le_mul_of_nonneg_right hCcH (by unfold likelihoodScale; positivity))
    have hr' := hOr.trans (mul_le_mul_of_nonneg_right hCrH (by unfold likelihoodScale; positivity))
    linarith
  dsimp only
  intro S₀ hS₀ S hS hsep
  let S' := S\O₀
  have hS' : S'⊆S := Finset.sdiff_subset
  have hSc' : S'⊆S_c := by
    intro i hi
    by_contra hn
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_compl.mpr hn))
  have hSr' (i : Fin N) (hi : i∈S') : i∉O_r := by
    intro ho; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ ho)
  have hdisp (i : Fin N) (hi : i∈S') : ∀ j,∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤B :=
    (hRgood i (hSr' i hi)).1
  have hd (i : Fin N) (hi : i∈S') (j : Fin N) (hj : j∈S') (hm : 0<F.mult L.I.a Z i j) :=
    pth_mult_unclipped L.I.a Z P Bs T pad Cf cf hF hP' hexp hf hy hu hSc (hSc' hi) (hSc' hj) hm (h_cl N (by omega))
  obtain ⟨_,_,hC0,_⟩ := cur_shift_cube_average L P Bs T pad Cf cf _ hF hL hh (rCur L) hr hr1 _ Dh hDh.le hdom
  have hC : ∀ i j,0≤L.I.Bker F.E false (rCur L) (Zh i) (Zh j) := fun i j=>(hC0 _ _).1
  have hCrows (i : Fin N) (hi : i∈S') := (hRgood i (hSr' i hi)).2.1.trans
    (mul_le_mul_of_nonneg_right hCrH (by unfold charge; positivity : 0≤charge N/rCur L^3))
  have hCcols (k : Fin N) : ∑ i∈S'.erase k,L.I.Bker F.E false (rCur L) (Zh i) (Zh k)≤H*(charge N/rCur L^3) := by
    by_cases hne : S'.Nonempty
    · obtain ⟨i,hi⟩ := hne
      have H := (hRgood i (hSr' i hi)).2.2 k
      have hsub : S'.erase k⊆(Finset.univ\O_r).erase k :=
        Finset.erase_subset_erase _ (fun j hj=>Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hSr' j hj⟩)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>hC i k)).trans
        (H.trans (mul_le_mul_of_nonneg_right hCrH (by unfold charge; positivity)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.erase_empty,Finset.sum_empty]
      unfold charge; positivity [show 0≤H by linarith]
  obtain ⟨hMr,hMc⟩ := cur_bad_source_rows L.I.a Z P Bs T pad Cf cf 20 (Cc*logScale N^mc) hF hP' hexp hf hy hu S_c S' hSc hSc'
  have hCr0 : 0≤Cc*logScale N^mc := by positivity
  have hmax : max 0 (Cc*logScale N^mc)≤H := max_le (by linarith) hCcH
  have hMrows (i : Fin N) := (hMr i).trans (mul_le_mul_of_nonneg_left hmax (by norm_num : (0:ℝ)≤1000))
  have hMcols (j : Fin N) := (hMc j).trans (mul_le_mul_of_nonneg_left hmax (by norm_num : (0:ℝ)≤1000))
  have hU' (i : Fin N) (hi : i∈S') : ‖(Zh i).2‖≤logScale N^2 := hSc.speed i (hSc' hi)
  have hmass0 (r : ℝ) (hrr : r∈shells F.E N) (k : Fin 4) : 0≤curShiftMass L Bs Cf cf D Dh U r k := by
    have hr' := hε.trans_le (pth_work_shell_range F hN₂ hF.env.beta r hrr).1
    obtain ⟨_,_,hM,_⟩ := cur_shift_kernel_mean L P hP Bs T pad Cf cf _ hF hL hI hN₃ χ hχ hε hr hr1 hεr' hRr'
      hpad hsmallτ hRτ hGτ hhat hprob hhatD Dh hDh.le hdom r hr' k
    unfold curShiftMass
    have hM' : 0≤curShiftMean L Bs Cf cf Dh r k := hM
    dsimp only
    have hRf : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity [Real.pi_pos])) (by positivity [coarseMassK_nonneg Cf cf hCf.le])) hM'
  have hmass' (r : ℝ) (hrr : r∈shells F.E N) (j : Fin 4) : curShiftMass L Bs Cf cf D Dh U r j≤H*curShiftBudgetBase L j := by
    have H' := hmass hN₃ L hh hh1 hhR hr r (hε.trans_le (pth_work_shell_range F hN₂ hF.env.beta r hrr).1)
      (pth_work_shell_range F hN₂ hF.env.beta r hrr).2 j
    have hbase : 0≤curShiftBudgetBase L j := by
      have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
      have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
      have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
      have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
      have hGG : 0<GG N := by unfold GG gg gz charge; positivity
      have hff : 0<ff N := by unfold ff; positivity
      fin_cases j <;> norm_num [curShiftBudgetBase] <;> positivity
    exact H'.trans (mul_le_mul_of_nonneg_right hCmH hbase)
  have hTest (r : ℝ) (hrr : r∈shells F.E N) (f : Bool) (j : Fin 4) :
      CurStarEvent (n:=n) (fun t=>curShiftTriple F L χ B r U Cf f (curShiftKernel F L χ r j) t (Zh,ξ))
        (curShiftMass L Bs Cf cf D Dh U r j) := hJtest _ hJ' r hrr f j
  obtain ⟨hQ,hscale⟩ := cur_shift_all_cost_scales hN₂ hF.env.beta
  obtain ⟨hr_eq,_⟩ := cur_scales_exact hN₂ L hI
  have hQ' : 1≤charge N/rCur L^3 := by rw [hr_eq]; exact hQ
  obtain ⟨O,hO,hwork⟩ := cur_shift_sample hN₃ L P Bs T pad Cf cf _ hF hL hI χ hχ Lip hLip' hP'
    hε hr hεr' hRr hexp hερ' hρ (by linarith [show 0≤scRf N from Real.rpow_nonneg (Nat.cast_nonneg _) _]) hs hsv hrd A hA.le (hAk F hF.env hF.ok.smoothed hε hερ')
    B hh hBR' hBV' (Zh,ξ) hξ S' S₀ (hS'.trans hS) hS₀ (fun i hi=>hsep i (hS' hi)) hd hdisp H hH hΛ hnH hQ'
    hC hCrows hCcols hMrows hMcols hU' D Dh hmass0 hmass' hTest
  refine ⟨O₀∪O,?_ ,?_⟩
  · have H' : ((O₀∪O).card:ℝ)≤(O₀.card:ℝ)+O.card := by exact_mod_cast Finset.card_union_le _ _
    have h₁ : 2*H*likelihoodScale N≤2*K*logScale N^m*likelihoodScale N := by
      have H' : logScale N^k≤logScale N^m := pow_le_pow_right₀ hlog (by unfold m; omega)
      have he : H≤K*logScale N^m := mul_le_mul_of_nonneg_left H' (by linarith)
      have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)) (show 0≤likelihoodScale N by unfold likelihoodScale; positivity)
      simpa only [mul_assoc] using he'
    have h₂ : 3840000*logScale N*H^3*likelihoodScale N=3840000*K^3*logScale N^m*likelihoodScale N := by
      unfold H m; rw [mul_pow,←pow_mul, pow_succ]; ring
    unfold C
    calc
      _ ≤ _ := H'
      _ ≤ 2*H*likelihoodScale N+3840000*logScale N*H^3*likelihoodScale N := add_le_add hO₀ hO
      _ ≤ 2*K*logScale N^m*likelihoodScale N+3840000*K^3*logScale N^m*likelihoodScale N := add_le_add h₁ h₂.le
      _ = _ := by ring
  · have he : S\(O₀∪O)=S'\O := by ext i; simp [S',and_assoc,not_or]
    rw [he]
    refine hwork.trans ?_
    have hs' : L.I.h^2*scRf N*(curShiftBudgetBase L 0+curShiftBudgetBase L 1+2*likelihoodScale N*scM F.E.β N*(charge N/rCur L^3))+
            L.I.h*curShiftBudgetBase L 2+curShiftBudgetBase L 3≤8*(N:ℝ)^(-3135*eta)*(likelihoodScale N*L.I.h) := by
      simpa [curShiftBudgetBase,hI.1,hr_eq] using hscale
    have hCstar0 : 0≤Cstar := by unfold Cstar; positivity
    refine (mul_le_mul_of_nonneg_left hs' (by positivity : 0≤Cstar*16*logScale N*H^3)).trans ?_
    have H' := h_a N (by omega)
    have he' : Cstar*16*logScale N*H^3*(8*(N:ℝ)^(-3135*eta)*(likelihoodScale N*L.I.h))=
        (128*Cstar*K^3*logScale N^m*(N:ℝ)^(-c))*tiny L c := by
      have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
      have hrpow : (N:ℝ)^(-3135*eta)=(N:ℝ)^(-c)*(N:ℝ)^(-c) := by
        rw [←Real.rpow_add hn]
        congr 1
        unfold c
        ring
      unfold H m tiny
      rw [mul_pow,←pow_mul,pow_succ,hrpow]
      ring
    rw [he']
    exact mul_le_of_le_one_left (by unfold tiny likelihoodScale; positivity) H'

end ChaosF.Proofs
