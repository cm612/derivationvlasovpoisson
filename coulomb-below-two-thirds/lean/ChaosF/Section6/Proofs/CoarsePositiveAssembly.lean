module
public import ChaosF.Section6.Proofs.CoarseQuadTest
public import ChaosF.Section6.Proofs.CoarseListAssembly
public import ChaosF.Section6.Proofs.CoarseForestEvent
public import ChaosF.Section6.Proofs.CoarseRowEvent
public import ChaosF.Section6.Proofs.CoarseSpeed
public import ChaosF.Section6.Proofs.CoarseLaw

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

structure CoarsePositive (F : Pred) (N : ℕ) (s A Λ : ℝ) (Z : Config N) (S : Finset (Fin N)) : Prop where
  missing : (Sᶜ.card : ℝ) ≤ Λ*likelihoodScale N
  closed : ∀ i ∈ S, ∀ k, (F.cgraph s Z A).Adj i k → k ∈ S
  comp : ∀ i ∈ S, ((F.ccomp s Z A i).card : ℝ) ≤ Λ
  speed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N^2
  rows : ∀ i ∈ S, ∑ k ∈ univ.erase i, (F.bplus s Z i k + F.crow s Z i k + F.drow s Z i k) ≤ Λ
  cols : ∀ k, ∑ i ∈ S.erase k, (F.bplus s Z i k + F.crow s Z i k + F.drow s Z i k) ≤ Λ
  sumJ : ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A + 1) (F.hor N) i j ≤ Λ * (N * scTau N * scRho N + likelihoodScale N * jStar N)
  sumB : ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A + 1) (F.hor N) i j * ∑ k ∈ (univ.erase i).erase j, F.crow s Z i k ≤
    Λ * (N * scTau N * scRho N * (gz 16 N * scTau N ^ 2 * gg N ^ 3) + likelihoodScale N * jStar N)
  sumC : ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A + 1) (F.hor N) i j * ∑ k ∈ (S.erase i).erase j, ∑ l ∈ ((S.erase i).erase j).erase k,
    (if (F.cgraph s Z A).Adj k l then min 1 (F.Bw s Z (Icc F.α F.θ) i k) else 0) ≤
      Λ * (N * scTau N * scRho N * (scTau N ^ 2 * ff N) + likelihoodScale N * jStar N)

theorem coarsePositive_to_Coarse {F : Pred} {N : ℕ} {s A Λ : ℝ} {Z : Config N} {S : Finset (Fin N)}
    (h : CoarsePositive F N s A Λ Z S)
    (hd : ∀ i ∈ S, ∀ j, ∀ u₁ ∈ Icc F.α F.θ, ∀ u₂ ∈ Icc F.α F.θ, u₁ ≤ u₂ →
    scTau N * ‖∫ u in u₁..u₂, (charge N • ∑ k ∈ (univ.erase i).erase j, (1 - F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2) • F.KR (F.rel s Z i k u).1 -
      ChaosF.E F.E.f u (F.path s Z i u).1)‖ ≤ scRf N * gz (-3) N) :
    F.Coarse s Z A Λ S := ⟨h.missing,h.closed,h.comp,h.speed,h.rows,h.cols,hd,h.sumJ,h.sumB,h.sumC⟩

set_option maxHeartbeats 750000 in
theorem coarse_positive_assembly (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ)
    (hA : 20 ≤ A) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ k N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N →
      ∀ μ : Measure Phase, μ = F.hatLaw N s ∨ μ = RepulsiveChaos.markLaw F.E.f s →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z ∈ G, ∃ S : Finset (Fin N), S ⊆ F.canon s Z A 2000 ∧
          CoarsePositive F N s A (C*logScale N^k) Z S := by
  by_cases hpad0 : 0 < pad
  swap
  · exact ⟨1,one_pos,0,2,fun F N s _ h => (hpad0 h.env.data.pad_pos).elim⟩
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,0,2,fun F N s _ h => (hCf h.env.data.C_pos).elim⟩
  by_cases hcf : 0 < cf
  swap
  · exact ⟨1,one_pos,0,2,fun F N s _ h => (hcf h.env.data.c_pos).elim⟩
  let a' := a+20
  have ha' : 0 < a' := by unfold a'; positivity
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨D,hD,Nlaw,hLaw⟩ := coarse_laws P hP Bs T pad Cf cf
  let K := 1+D
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨Nsc,hsc⟩ := coarse_large_scales pad Cf hpad0
  obtain ⟨Cv,hCv,Nv,hv⟩ := coarse_speed_product T pad Cf cf K a' hCf hcf hK ha'
  obtain ⟨Nvsc,hvsc⟩ := coarse_speed_scale Cv hCv
  obtain ⟨Cr,hCr,kr,Nr,hr⟩ := coarse_row_event P Bs T pad Cf cf K a' hCf.le hK ha'
  obtain ⟨Cf₁,hCf₁,kf,Nf,hf⟩ := coarse_forest_event a' ha' (α:=Phase)
  have hM0 : 0 ≤ K*coarseMassK Cf cf := mul_nonneg hK (coarseMassK_nonneg Cf cf hCf.le)
  obtain ⟨Nfsc,hfsc⟩ := coarse_forest_scale (A+1) Cf (K*coarseMassK Cf cf) (by positivity) hCf.le hM0
  let k := kr+kf+3
  let CJ := coarseJconst A K Cf cf
  let CB := coarseBconst K Cf cf
  let CC := coarseCconst K Cf cf
  let CE := coarseEconst A K Cf cf
  let CJcap := 2000*8*(A+1)
  let C := 1+Cf₁+2000*(Cr+Cv)+2000+Cr+2*Real.exp 1*CJ+8*(a'+1)*CJcap+
    2*Real.exp 1*CJ*CC+18*(a'+1)*CJcap*Cr+2*Real.exp 1*CJ*CB*CE+32*(a'+1)*CJcap*Cr*2000
  have hmass := coarseMassK_nonneg Cf cf hCf.le
  have hCJ : 0 ≤ CJ := by unfold CJ coarseJconst; positivity
  have hCB : 0 ≤ CB := by unfold CB coarseBconst; positivity
  have hCC : 0 ≤ CC := by unfold CC coarseCconst; positivity
  have hCE : 0 ≤ CE := by unfold CE coarseEconst; positivity
  have hCJcap : 0 ≤ CJcap := by unfold CJcap; positivity
  refine ⟨C,by unfold C; positivity,k,max Nlaw (max Nsc (max Nv (max Nvsc (max Nr (max Nf Nfsc))))),?_⟩
  intro F N s hN h μ hμ
  obtain ⟨hprob,_,_,hμK⟩ := hLaw F N s (by omega) h μ hμ
  letI := hprob
  obtain ⟨hpad,hsmall,hscale⟩ := hsc N (by omega) h.two
  have hs : s ∈ Icc 0 T := ⟨h.ok.start.trans h.mem.1, h.mem.2.trans (by rw [←h.time]; exact h.ok.stop)⟩
  have hdata := h.env.data
  rw [h.time] at hdata
  obtain ⟨Gv,hGv,hv'⟩ := hv F.E.f hdata N (by omega) h.two s hs μ hμK
  obtain ⟨Gr,hGr,hr'⟩ := hr F N s (by omega) h hpad hsmall hscale μ hμK
  let E := coarseEncounter F N s ((A+1)*scRf N) (coarseSpeedCap N) Cf
  have hE := coarseEncounter_meas s ((A+1)*scRf N) (coarseSpeedCap N) P Bs T pad Cf cf h hpad
  have hEs : ∀ z z', E z z' ↔ E z' z := coarseEncounter_symm _ _ _ _ _ _
  have hRpos : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)) _
  have hUpos : 0 < coarseSpeedCap N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)) _
  have hEm (z : Phase) : μ {z' | E z z'} ≤ ENNReal.ofReal (coarseEdgeBound N) := by
    refine (coarseEncounter_prob s ((A+1)*scRf N) (coarseSpeedCap N) P Bs T pad Cf cf h hpad (by positivity) hUpos μ K hK hμK z).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc 16 K _]
    exact hfsc N (by omega) h.two
  obtain ⟨Gf,hGf,hGfp,hf'⟩ := hf N (by omega) h.two μ E hE hEs hEm
  obtain ⟨Gj,hGj,hj'⟩ := coarse_pair_event s A a' P Bs T pad Cf cf h hpad hsmall hA0 ha' μ K hK hμK
  obtain ⟨Gb,hGb,hb'⟩ := coarse_triple_event s A a' P Bs T pad Cf cf h hpad hsmall hscale hA0 ha' μ K hK hμK
  obtain ⟨Gc,hGc,hc'⟩ := coarse_quad_event s A a' P Bs T pad Cf cf h hpad hsmall hscale hA0 ha' μ K hK hμK
  let H : Fin 6 → Set (Config N) := ![Gv,Gr,Gf,Gj,Gb,Gc]
  let G := ⋂ i, H i
  have hHm : ∀ i, MeasurableSet (H i) := by intro i; fin_cases i <;> first | exact hGv.1 | exact hGr.1 | exact hGf | exact hGj.1 | exact hGb.1 | exact hGc.1
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N from le_trans (by decide :1≤2) h.two)) (by norm_num [eta])
  have hPall (i : Fin 6) : (Measure.pi fun _ : Fin N => μ) (H i)ᶜ ≤ ENNReal.ofReal (2*Real.exp (-a'*likelihoodScale N)) := by
    fin_cases i
    · exact hGv.2.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-a'*likelihoodScale N)]))
    · exact hGr.2.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-a'*likelihoodScale N)]))
    · exact hGfp
    · exact hGj.2.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-a'*likelihoodScale N)]))
    · exact hGb.2.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-a'*likelihoodScale N)]))
    · exact hGc.2.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-a'*likelihoodScale N)]))
  refine ⟨G,⟨MeasurableSet.iInter hHm,?_⟩,?_⟩
  · change (Measure.pi fun _ : Fin N => μ) (⋂ i, H i)ᶜ ≤ _
    rw [compl_iInter]
    refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun i _ => hPall i).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [one_mul]
    have he : (6:ℝ)*(2*Real.exp (-a'*likelihoodScale N)) =
        Real.exp (-a*likelihoodScale N)*(12*Real.exp (-20*likelihoodScale N)) := by
      unfold a'
      rw [show Real.exp (-a*likelihoodScale N)*(12*Real.exp (-20*likelihoodScale N)) =
        12*(Real.exp (-a*likelihoodScale N)*Real.exp (-20*likelihoodScale N)) by ring,←Real.exp_add]
      have he : -(a+20)*likelihoodScale N = -a*likelihoodScale N + -20*likelihoodScale N := by ring
      rw [he]
      ring
    change (6:ℝ)*(2*Real.exp (-a'*likelihoodScale N)) ≤ Real.exp (-a*likelihoodScale N)
    rw [he]
    have hh : 12*Real.exp (-20*likelihoodScale N) ≤ 1 := by
      rw [show -20*likelihoodScale N = -(20*likelihoodScale N) by ring,Real.exp_neg]
      have h1 := Real.add_one_le_exp (20*likelihoodScale N)
      have h2 : 12 ≤ Real.exp (20*likelihoodScale N) := by linarith
      have h3 : 0 < Real.exp (20*likelihoodScale N) := Real.exp_pos _
      exact (mul_inv_le_iff₀ h3).mpr (by simpa using h2)
    exact mul_le_of_le_one_right (Real.exp_pos _).le hh
  · intro Z hZ
    have hZall (i : Fin 6) : Z ∈ H i := mem_iInter.mp hZ i
    have hvt := hv' Z (hZall 0)
    obtain ⟨Dr,hDc,hDr,hDcol⟩ := hr' Z (hZall 1)
    have hfc := hf' Z (hZall 2)
    obtain ⟨hVcap,hCp⟩ := hvsc N (by omega) h.two
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N h.two
    obtain ⟨hvs,hfast⟩ := coarse_speed_det Z Cv hL hVcap hCp hvt
    obtain ⟨S,hS,hSc⟩ := coarse_retained_det s A (coarseSpeedCap N) Cf (Cr*logScale N^kr) Z Dr hDr hDcol
    have hgraph := coarseFullGraph_contains s A (coarseSpeedCap N) P Bs T pad Cf cf h hpad hA0 hUpos Z hvs
    obtain ⟨hcanon,hclosed,hcomp⟩ := coarseGraph_list_canon s A Z _ hgraph 2000 S hS.graphClosed hS.graphSmall hS.velocity
    refine ⟨S,hcanon,?_⟩
    let L := logScale N
    let p := likelihoodScale N
    have hLk : 1 ≤ L^k := one_le_pow₀ hL
    have hLkr : L^kr ≤ L^k := pow_le_pow_right₀ hL (by unfold k; omega)
    have hLkf : L^kf ≤ L^k := pow_le_pow_right₀ hL (by unfold k; omega)
    have hL1 : L ≤ L^k := by simpa using pow_le_pow_right₀ hL (show 1≤k by unfold k; omega)
    have hL3 : L^3 ≤ L^k := pow_le_pow_right₀ hL (by unfold k; omega)
    have hPJ : 0 ≤ 2*Real.exp 1*CJ := by positivity
    have hPJ' : 0 ≤ 8*(a'+1)*CJcap := by positivity
    have hPB : 0 ≤ 2*Real.exp 1*CJ*CC := by positivity
    have hPB' : 0 ≤ 18*(a'+1)*CJcap*Cr := by positivity
    have hPC : 0 ≤ 2*Real.exp 1*CJ*CB*CE := by positivity
    have hPC' : 0 ≤ 32*(a'+1)*CJcap*Cr*2000 := by positivity
    have hC1 : Cr ≤ C := by unfold C; linarith [hCr,hCv,hCf₁,hPJ,hPJ',hPB,hPB',hPC,hPC']
    have hrow : Cr*L^kr ≤ C*L^k := mul_le_mul hC1 hLkr (pow_nonneg (by linarith) _) (by unfold C; positivity)
    have hSc' : (Sᶜ.card:ℝ) ≤ ((univ.filter fun i => 2000 < (coarseGraphComp (coarseFullGraph F N s A (coarseSpeedCap N) Cf Z) i).card).card:ℝ)+2000*((Dr.card:ℝ)+((univ.filter fun i : Fin N => L^2 < ‖(Z i).2‖).card:ℝ)) := by exact_mod_cast hSc
    have hloss : (Sᶜ.card:ℝ) ≤ (Cf₁+2000*(Cr+Cv))*L^k*p := by
      have hfc' : ((univ.filter fun i => 2000 < (coarseGraphComp (coarseFullGraph F N s A (coarseSpeedCap N) Cf Z) i).card).card:ℝ) ≤ Cf₁*L^kf*p := hfc
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLkf hCf₁.le) (by linarith : 0≤p)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLkr hCr.le) (by linarith : 0≤p)
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLk hCv.le) (by linarith : 0≤p)
      have h4 := hSc'.trans (add_le_add hfc' (mul_le_mul_of_nonneg_left (add_le_add hDc hfast) (by norm_num)))
      nlinarith
    have hCbig : Cf₁+2000*(Cr+Cv) ≤ C := by unfold C; linarith [hPJ,hPJ',hPB,hPB',hPC,hPC',hCr]
    have hCcomp : (2000:ℝ) ≤ C := by unfold C; linarith [hPJ,hPJ',hPB,hPB',hPC,hPC',hCr,hCv,hCf₁]
    let LJ := CJcap*jStar N
    let LB := Cr*L^kr
    have hJS : 0 ≤ jStar N := by unfold jStar charge scRho scRf powScale; positivity
    have hLJ : 0 ≤ LJ := mul_nonneg hCJcap hJS
    have hLB : 0 ≤ LB := by unfold LB; positivity
    have hJrow : ∀ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j ≤ LJ := by
      intro i hi
      exact (coarseJ_row s A (coarseSpeedCap N) P Bs T pad Cf cf h hpad hsmall hA0 hUpos Z hvs S 2000 hS.graphSmall i hi).trans_eq (by unfold LJ CJcap; ring)
    obtain ⟨hCrow,hCcol,hBrow⟩ := coarse_retained_BC_rows s A (coarseSpeedCap N) Cf LB Z S h.two hS
    have hErow := coarseAdjReal_row (F.cgraph s Z A) (coarseFullGraph F N s A (coarseSpeedCap N) Cf Z) hgraph S 2000 hS.graphSmall
    have hp1 := hj' Z (hZall 3) S LJ hLJ hJrow
    have hp2 := hb' Z (hZall 4) S LJ LB hLJ hLB hJrow hCrow hCcol
    have hp3 := hc' Z (hZall 5) S LJ LB 2000 hLJ hLB (by norm_num) hS.velocity hJrow hBrow hErow
    have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
    have hρ : 0 ≤ scRho N := by unfold scRho powScale; positivity
    have hgz : 0 ≤ gz 16 N := by unfold gz; positivity
    have hgg : 0 ≤ gg N := by unfold gg charge scTau scRf powScale; positivity
    have hff : 0 ≤ ff N := by unfold ff scTau scRf powScale; positivity
    have hbaseJ : 0 ≤ (N:ℝ)*scTau N*scRho N := by positivity
    have hbaseB : 0 ≤ (N:ℝ)*scTau N*scRho N*(gz 16 N*scTau N^2*gg N^3) := mul_nonneg hbaseJ (mul_nonneg (mul_nonneg hgz (sq_nonneg _)) (pow_nonneg hgg 3))
    have hbaseC : 0 ≤ (N:ℝ)*scTau N*scRho N*(scTau N^2*ff N) := mul_nonneg hbaseJ (mul_nonneg (sq_nonneg _) hff)
    have hbaseP : 0 ≤ p*jStar N := mul_nonneg (zero_le_one.trans hp) hJS
    have hCJ1 : 2*Real.exp 1*CJ ≤ C := by unfold C; linarith
    have hCJ2 : 8*(a'+1)*CJcap ≤ C := by unfold C; linarith
    have hCC1 : 2*Real.exp 1*CJ*CC ≤ C := by unfold C; linarith
    have hCC2 : 18*(a'+1)*CJcap*Cr ≤ C := by unfold C; linarith
    have hCE1 : 2*Real.exp 1*CJ*CB*CE ≤ C := by unfold C; linarith
    have hCE2 : 32*(a'+1)*CJcap*Cr*2000 ≤ C := by unfold C; linarith
    have hC0 : 0 ≤ C := by unfold C; positivity
    have hJ1 : 2*Real.exp 1*CJ ≤ C*L^k := hCJ1.trans (by simpa using mul_le_mul_of_nonneg_left hLk hC0)
    have hJ2 : 8*(a'+1)*CJcap ≤ C*L^k := hCJ2.trans (by simpa using mul_le_mul_of_nonneg_left hLk hC0)
    have hB1 : (2*Real.exp 1*CJ*CC)*L ≤ C*L^k := mul_le_mul hCC1 hL1 (by linarith) hC0
    have hB2 : (18*(a'+1)*CJcap*Cr)*L^kr ≤ C*L^k := mul_le_mul hCC2 hLkr (by positivity) hC0
    have hC1' : (2*Real.exp 1*CJ*CB*CE)*L^3 ≤ C*L^k := mul_le_mul hCE1 hL3 (by positivity) hC0
    have hC2' : (32*(a'+1)*CJcap*Cr*2000)*L^kr ≤ C*L^k := mul_le_mul hCE2 hLkr (by positivity) hC0
    refine ⟨hloss.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbig (by positivity)) (by linarith)),
      hclosed,?_,hS.velocity,(fun i hi => (hS.rows i hi).trans hrow),(fun j => (hS.cols j).trans hrow),?_,?_,?_⟩
    · intro i hi
      exact (show ((F.ccomp s Z A i).card:ℝ) ≤ 2000 by exact_mod_cast hcomp i hi).trans (hCcomp.trans (by simpa using mul_le_mul_of_nonneg_left hLk (show 0≤C by unfold C; positivity)))
    · refine hp1.trans ?_
      calc
        _ = (2*Real.exp 1*CJ)*((N:ℝ)*scTau N*scRho N)+(8*(a'+1)*CJcap)*(p*jStar N) := by unfold LJ CJ p; ring
        _ ≤ (C*L^k)*((N:ℝ)*scTau N*scRho N)+(C*L^k)*(p*jStar N) := add_le_add
          (mul_le_mul_of_nonneg_right hJ1 hbaseJ) (mul_le_mul_of_nonneg_right hJ2 hbaseP)
        _ = _ := by unfold L p; ring
    · refine hp2.trans ?_
      calc
        _ = ((2*Real.exp 1*CJ*CC)*L)*((N:ℝ)*scTau N*scRho N*(gz 16 N*scTau N^2*gg N^3))+
          ((18*(a'+1)*CJcap*Cr)*L^kr)*(p*jStar N) := by unfold LJ LB CJ CC L p; ring
        _ ≤ (C*L^k)*((N:ℝ)*scTau N*scRho N*(gz 16 N*scTau N^2*gg N^3))+(C*L^k)*(p*jStar N) :=
          add_le_add (mul_le_mul_of_nonneg_right hB1 hbaseB) (mul_le_mul_of_nonneg_right hB2 hbaseP)
        _ = _ := by unfold L p; ring
    · refine hp3.trans ?_
      calc
        _ = ((2*Real.exp 1*CJ*CB*CE)*L^3)*((N:ℝ)*scTau N*scRho N*(scTau N^2*ff N))+
          ((32*(a'+1)*CJcap*Cr*2000)*L^kr)*(p*jStar N) := by unfold LJ LB CJ CB CE L p; ring
        _ ≤ (C*L^k)*((N:ℝ)*scTau N*scRho N*(scTau N^2*ff N))+(C*L^k)*(p*jStar N) :=
          add_le_add (mul_le_mul_of_nonneg_right hC1' hbaseC) (mul_le_mul_of_nonneg_right hC2' hbaseP)
        _ = _ := by unfold L p; ring
end ChaosF.Proofs
