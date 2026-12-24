module
public import RepulsiveChaos.Blocks.Comparison.Defs
public import RepulsiveChaos.Step.Virial
public import RepulsiveChaos.Likelihood.ShellProof
public import RepulsiveChaos.Infra.Flow.Density

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Filter Classical

/-- A fixed block path is the autonomous path launched at the block's initial array. -/
theorem lw_block_path {N : ℕ} (δ σ : ℝ) (hN : 1≤N) (hσ : 0<σ) (hσ' : σ<1)
    (b : PhysicalBlock N) (hδb : b.δ=δ) (hσb : b.σ=σ) (hg : b.initial∈goodInitial δ σ) :
    blockInitial b∈goodInitial δ σ ∧ ∀ u,blockPath b u=particleFlow δ σ u (blockInitial b) := by
  have hgf := particleFlow_grp (δ:=δ) (σ:=σ) hN hσ hσ'
  refine ⟨?_,?_⟩
  · simp only [blockInitial,blockPath]
    rw [hδb,hσb]
    exact (hgf.2.2 (b.t₀+0) b.initial).2 hg
  · intro u
    simp only [blockPath,blockInitial]
    rw [hδb,hσb,hgf.2.1 u (b.t₀+0) b.initial,show u+(b.t₀+0)=b.t₀+u by ring]

/-- Fixed-pair price for window estimates. The radial cap gives
q |F_core(x)| |x| ≤ 4 scatterS², a harmless factor four here. -/
theorem lw_window_pair_price {N : ℕ} (δ σ T pad Cdata cdata : ℝ) (hN : 1≤N) (hσ : σ<1)
    (b : PhysicalBlock N) (hδb : b.δ=δ) (hσb : b.σ=σ)
    (hf : RepulsiveData T pad Cdata cdata b.f) (u : ℝ) (hu : b.t₀+u∈paddedWindow T pad)
    (i j : Fin N) :
    pairAbs b u i j ≤ (4*|Cdata|+1)*((scatterS δ N)^2+
      physicalPairForce δ σ (blockPath b u) i j*pairSpeed (blockPath b u) i j) := by
  let X := blockPath b u
  let r := ‖(X i).1-(X j).1‖
  let w := pairSpeed X i j
  let q := charge N
  let ε := coreRadius δ N
  let s := scatterS δ N
  let F := physicalPairForce δ σ X i j
  have hq : 0≤q := by unfold q charge;positivity
  have hε : 0<ε := coreRadius_pos hN δ
  have hr : 0≤r := norm_nonneg _
  have hw : 0≤w := norm_nonneg _
  have hF : 0≤F := by unfold F physicalPairForce charge;positivity
  have hs : s^2=q/ε := Real.sq_sqrt (div_nonneg hq hε.le)
  have hFr : F*r≤4*s^2 := by
    have hcap := virial_core_cap (σ:=σ) hε hσ ((X i).1-(X j).1)
    have hh : 4/(ε+r)^2*r≤4/ε := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hε]
      nlinarith [mul_nonneg hε.le hr,sq_nonneg ε,sq_nonneg r]
    calc
      F*r≤q*(4/(ε+r)^2*r) := by
        change q*‖coreForce ε σ ((X i).1-(X j).1)‖*r≤_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcap hr) hq
      _≤q*(4/ε) := mul_le_mul_of_nonneg_left hh hq
      _ = _ := by rw [hs];ring
  have hdiff : ‖score b.f (b.t₀+u) (X i)-score b.f (b.t₀+u) (X j)‖≤Cdata*(r+w) :=
    (shell_score_lip hf hu _ _).trans (mul_le_mul_of_nonneg_left (shell_phase_norm_sub_le _ _) hf.C_pos.le)
  have hraw : pairAbs b u i j≤Cdata*(4*s^2+F*w) := by
    unfold pairAbs
    rw [hδb,hσb]
    change |inner ℝ (q • coreForce ε σ ((X i).1-(X j).1)) (score b.f (b.t₀+u) (X i)-score b.f (b.t₀+u) (X j))|≤_
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hq]
    change F*‖score b.f (b.t₀+u) (X i)-score b.f (b.t₀+u) (X j)‖≤_
    calc _≤F*(Cdata*(r+w)) := mul_le_mul_of_nonneg_left hdiff hF
      _=Cdata*(F*r+F*w) := by ring
      _≤_ := mul_le_mul_of_nonneg_left (add_le_add hFr le_rfl) hf.C_pos.le
  have hC : Cdata≤4*|Cdata|+1 := by linarith [le_abs_self Cdata,abs_nonneg Cdata]
  have hC4 : 4*Cdata≤4*|Cdata|+1 := by linarith [le_abs_self Cdata]
  refine hraw.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hC4 (sq_nonneg s),mul_le_mul_of_nonneg_right hC (mul_nonneg hF hw)]

/-- Reindex increasing pairs by their larger rather than smaller endpoint. -/
theorem lw_pair_order {N : ℕ} (J : Finset (Fin N)) (F : Fin N→Fin N→ℝ) :
    (∑ j∈J,∑ i∈J.filter (fun i=>i<j),F i j)=∑ i∈J,∑ j∈J.filter (fun j=>i<j),F i j := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]

set_option maxHeartbeats 1200000 in
/-- LW2-12: projected virial applied to a fixed finite group on any window. -/
theorem group_window (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (b : PhysicalBlock N), b.δ = δ → b.σ = σ → RepulsiveData T pad Cdata cdata b.f → b.initial ∈ goodInitial δ σ →
      b.t₀ ∈ Icc 0 T → b.t₀ + b.len ≤ T → ∀ (J : Finset (Fin N)), 1 ≤ J.card → J.card ≤ m₀ → ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ≤ b.len →
        ∫ u in Icc a c, ∑ j ∈ J, ∑ i ∈ J.filter (fun i => i < j), pairAbs b u i j ≤
          C*((m₀:ℝ)^2*(scatterS δ N)^2*(c-a)+scatterS δ N*((m₀:ℝ)^3*scatterS δ N+m₀*
            physicalExterior δ σ (blockPath b) (fun _ => J) a c)) := by
  obtain ⟨Cv,hCv,hVir⟩ := projected_virial δ σ hδ hδ' hσ hσ'
  let M := 4*|Cdata|+1
  let C := M*(1+Cv)
  have hM : 0<M := by unfold M;positivity
  refine ⟨C,by unfold C;positivity,1,?_⟩
  intro N hN b hδb hσb hf hg ht₀ htlen J hJ hm₀ a c ha hac hc
  obtain ⟨hY,hpath⟩ := lw_block_path δ σ hN hσ hσ' b hδb hσb hg
  let s := scatterS δ N
  let E := physicalExterior δ σ (blockPath b) (fun _=>J) a c
  let W := fun u=>∑ i∈J,∑ j∈J.filter (fun j=>i<j),physicalPairForce δ σ (blockPath b u) i j*(1+pairSpeed (blockPath b u) i j/s)
  let entry : Fin N→ℝ := fun i=>if i∈J then a else c+1
  have hs : 0<s := by unfold s scatterS;exact Real.sqrt_pos.2 (div_pos (by unfold charge;positivity) (coreRadius_pos hN δ))
  have hentry (u : ℝ) (hu : u∈Icc a c) : activeLabels entry u=J := by
    ext i
    unfold activeLabels entry
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : i∈J
    · simp [hi,hu.1]
    · simp [hi,show ¬c+1≤u by linarith [hu.2]]
  have hAct (u : ℝ) (hu : u∈Icc a c) : (activeLabels entry u).card≤m₀ := by rw [hentry u hu];exact hm₀
  have hV := hVir N hN (blockInitial b) hY a c hac m₀ (hJ.trans hm₀) entry hAct
  have hEqW : physicalWeightedWork δ σ (fun u=>particleFlow δ σ u (blockInitial b)) (activeLabels entry) a c = ∫ u in Icc a c,W u := by
    unfold physicalWeightedWork W s
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    dsimp only
    rw [hentry u hu,← hpath u]
  have hEqE : physicalExterior δ σ (fun u=>particleFlow δ σ u (blockInitial b)) (activeLabels entry) a c = E := by
    unfold physicalExterior E
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    dsimp only
    rw [hentry u hu,← hpath u]
  rw [hEqW,hEqE] at hV
  have hE0 : 0≤E := by unfold E physicalExterior;exact integral_nonneg fun u=>Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>by unfold physicalPairForce charge;positivity
  have hwin (u : ℝ) (hu : u∈Icc a c) : b.t₀+u∈paddedWindow T pad := stop_padded hf ⟨by linarith [ht₀.1,hu.1],by linarith [hu.2]⟩
  have hP (u : ℝ) (hu : u∈Icc a c) (i j : Fin N) : pairAbs b u i j≤M*(s^2+s*(physicalPairForce δ σ (blockPath b u) i j*(1+pairSpeed (blockPath b u) i j/s))) := by
    refine (lw_window_pair_price δ σ T pad Cdata cdata hN hσ' b hδb hσb hf u (hwin u hu) i j).trans ?_
    have hF : 0≤physicalPairForce δ σ (blockPath b u) i j := by unfold physicalPairForce charge;positivity
    apply mul_le_mul_of_nonneg_left _ hM.le
    have he : s*(physicalPairForce δ σ (blockPath b u) i j*(1+pairSpeed (blockPath b u) i j/s))=
      s*physicalPairForce δ σ (blockPath b u) i j+physicalPairForce δ σ (blockPath b u) i j*pairSpeed (blockPath b u) i j := by field_simp [hs.ne'] <;> ring
    rw [he]
    linarith [mul_nonneg hs.le hF]
  have hPt (u : ℝ) (hu : u∈Icc a c) : (∑ i∈J,∑ j∈J.filter (fun j=>i<j),pairAbs b u i j)≤M*((m₀:ℝ)^2*s^2+s*W u) := by
    refine (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hP u hu i j).trans ?_
    have he : (∑ i∈J,∑ j∈J.filter (fun j=>i<j),M*(s^2+s*(physicalPairForce δ σ (blockPath b u) i j*(1+pairSpeed (blockPath b u) i j/s)))) =
        M*((∑ i∈J,∑ j∈J.filter (fun j=>i<j),s^2)+s*W u) := by unfold W;simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_assoc]
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hM.le
    apply add_le_add _ le_rfl
    calc
      (∑ i∈J,∑ j∈J.filter (fun j=>i<j),s^2)≤(∑ i∈J,∑ j∈J,s^2) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j=>i<j) J) (fun _ _ _=>sq_nonneg s)
      _ = (J.card:ℝ)^2*s^2 := by simp only [Finset.sum_const,nsmul_eq_mul];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm₀) 2) (sq_nonneg _)
  have hGood : b.initial∈goodInitial b.δ b.σ := by rw [hδb,hσb];exact hg
  have hsub : Icc a c⊆Icc 0 b.len := Icc_subset_Icc ha hc
  have hWinAll (u : ℝ) (hu : u∈Icc 0 b.len) : b.t₀+u∈paddedWindow T pad :=
    stop_padded hf ⟨by linarith [ht₀.1,hu.1],by linarith [hu.2]⟩
  have hPairI (i j : Fin N) : IntegrableOn (fun u=>pairAbs b u i j) (Icc a c) :=
    (work_K_contOn b hf hGood hN (by rw [hσb];exact hσ) (by rw [hσb];exact hσ') i j a c hsub hWinAll).integrableOn_Icc
  have hL : IntegrableOn (fun u=>∑ i∈J,∑ j∈J.filter (fun j=>i<j),pairAbs b u i j) (Icc a c) :=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hPairI i j
  have hX : Continuous (blockPath b) := (particleFlow_cont_all b.δ b.σ b.initial).comp (continuous_const.add continuous_id)
  have hWc : Continuous W := by
    unfold W
    apply continuous_finsetSum _
    intro i _
    apply continuous_finsetSum _
    intro j _
    have hXi (i : Fin N) : Continuous (fun u=>blockPath b u i) := (continuous_apply i).comp hX
    have hF : Continuous (fun u=>physicalPairForce δ σ (blockPath b u) i j) := by
      unfold physicalPairForce
      exact continuous_const.mul (((coreForce_bound (coreRadius_pos hN δ) hσ hσ').1.comp ((continuous_fst.comp (hXi i)).sub (continuous_fst.comp (hXi j)))).norm)
    apply hF.mul
    apply continuous_const.add
    unfold pairSpeed
    exact (((continuous_snd.comp (hXi i)).sub (continuous_snd.comp (hXi j))).norm).div_const s
  have hWi : IntegrableOn W (Icc a c) := hWc.continuousOn.integrableOn_Icc
  have hCi : IntegrableOn (fun _ : ℝ=>(m₀:ℝ)^2*s^2) (Icc a c) := integrableOn_const
  have hh := setIntegral_mono_on hL ((hCi.add (hWi.const_mul s)).const_mul M) measurableSet_Icc hPt
  rw [integral_const_mul] at hh
  change (∫ u in Icc a c,∑ i∈J,∑ j∈J.filter (fun j=>i<j),pairAbs b u i j)≤M*(∫ u in Icc a c,(m₀:ℝ)^2*s^2+s*W u) at hh
  rw [integral_add hCi (hWi.const_mul s),integral_const_mul s W,setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hac),smul_eq_mul] at hh
  simp_rw [lw_pair_order J (pairAbs b _)]
  refine hh.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hV hs.le
  have h2 : 0≤(m₀:ℝ)^3*s+m₀*E := by positivity
  unfold C
  change M*((c-a)*((m₀:ℝ)^2*s^2)+s*(∫ u in Icc a c,W u))≤M*(1+Cv)*((m₀:ℝ)^2*s^2*(c-a)+s*((m₀:ℝ)^3*s+m₀*E))
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hM.le).trans
  nlinarith only [mul_nonneg hM.le (mul_nonneg hCv.le (mul_nonneg (mul_nonneg (sq_nonneg (m₀:ℝ)) (sq_nonneg s)) (sub_nonneg.mpr hac))),mul_nonneg hM.le (mul_nonneg hs.le h2)]

end RepulsiveChaos.BlockTestSplit
