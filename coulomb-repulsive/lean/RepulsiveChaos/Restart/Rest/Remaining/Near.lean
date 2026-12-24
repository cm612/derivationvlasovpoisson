module
public import RepulsiveChaos.Restart.Rest.Remaining.Kernel
public import RepulsiveChaos.Restart.Rest.Canonical.NearBasic
public import RepulsiveChaos.Likelihood.PrimitiveProof
public import RepulsiveChaos.Likelihood.ShellProof
public import RepulsiveChaos.Restart.Pure.Pairs
public import RepulsiveChaos.Step.Virial.Proofs
public import RepulsiveChaos.Step.Rest.ComponentFamily
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

set_option maxHeartbeats 500000 in
/-- Pointwise near-score price, including the three centring means.
The co-moving position factor is absorbed by the core even at zero. -/
theorem near_slice_pair_price (δ σ T pad Cdata cdata Cc : ℝ) (χ : ℝ→ℝ)
    (hχ : RadialCutoff χ) (hσ : σ<1) (N : ℕ) (hN : 2≤N)
    (f : ℝ→Phase→ℝ) (hf : RepulsiveData T pad Cdata cdata f)
    (t : ℝ) (ht : t∈Icc 0 T) (Z : Config N) (i j : Fin N)
    (hmean : ∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t|≤Cc*radiusR δ N) :
    charge N*|centredScore f (nearForce χ δ σ N) t (Z i) (Z j)| ≤
      (4*|Cdata| +3*|Cc| +1)*((scatterS δ N)^2+radiusR δ N+
        physicalPairForce δ σ Z i j*(scatterS δ N+pairSpeed Z i j)) := by
  let q := charge N
  let ε := coreRadius δ N
  let R := radiusR δ N
  let r := ‖(Z i).1-(Z j).1‖
  let w := pairSpeed Z i j
  let F := physicalPairForce δ σ Z i j
  let A := scatterS δ N
  have hq : 0≤q := by unfold q charge;positivity
  have hq1 : q≤1 := by
    unfold q charge
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤N by omega))
  have hε : 0<ε := coreRadius_pos (by omega)
  have hR : 0≤R := (radiusR_pos (by omega)).le
  have hr : 0≤r := norm_nonneg _
  have hw : 0≤w := norm_nonneg _
  have hf0 : 0≤F := by unfold F physicalPairForce charge; positivity
  have hA : 0≤A := Real.sqrt_nonneg _
  have hA2 : A^2=q/ε := Real.sq_sqrt (div_nonneg hq hε.le)
  have hK : ‖nearForce χ δ σ N ((Z i).1-(Z j).1)‖≤‖coreForce ε σ ((Z i).1-(Z j).1)‖ := by
    unfold nearForce radialForce
    rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2
  have hrF : F*r≤4*A^2 := by
    have hcap := virial_core_cap (σ:=σ) hε hσ ((Z i).1-(Z j).1)
    have hh : 4/(ε+r)^2*r≤4/ε := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hε]
      nlinarith [mul_nonneg hε.le hr,sq_nonneg ε,sq_nonneg r]
    calc F*r ≤ q*(4/(ε+r)^2*r) := by
            unfold F physicalPairForce
            change q*‖coreForce ε σ ((Z i).1-(Z j).1)‖*r≤_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcap hr) hq
      _ ≤ q*(4/ε) := mul_le_mul_of_nonneg_left hh hq
      _ = _ := by rw [hA2];ring
  have hwin := stop_padded hf ht
  have hdiff := shell_score_lip hf hwin (Z i) (Z j)
  have hdiff' : ‖score f t (Z i)-score f t (Z j)‖≤Cdata*(r+w) :=
    hdiff.trans (mul_le_mul_of_nonneg_left (shell_phase_norm_sub_le _ _) hf.C_pos.le)
  have hraw : q*|pairScore f (nearForce χ δ σ N) t (Z i) (Z j)| ≤ Cdata*(4*A^2+F*w) := by
    unfold pairScore
    calc q*|inner ℝ (score f t (Z i)-score f t (Z j)) (nearForce χ δ σ N ((Z i).1-(Z j).1))|
        ≤ q*(‖score f t (Z i)-score f t (Z j)‖*‖nearForce χ δ σ N ((Z i).1-(Z j).1)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hq
      _ ≤ q*(Cdata*(r+w)*‖coreForce ε σ ((Z i).1-(Z j).1)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hdiff' hK (norm_nonneg _) (mul_nonneg hf.C_pos.le (add_nonneg hr hw))) hq
      _ = Cdata*(F*r+F*w) := by unfold F physicalPairForce;change _ = Cdata*(q*‖coreForce ε σ ((Z i).1-(Z j).1)‖*r+q*‖coreForce ε σ ((Z i).1-(Z j).1)‖*w);ring
      _ ≤ Cdata*(4*A^2+F*w) := mul_le_mul_of_nonneg_left (add_le_add hrF (le_rfl : F*w≤F*w)) hf.C_pos.le
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t hwin).1
  have hm2 := abs_integral_le_of_bound (markLaw f t)
    (g:=fun a=>∫ b,pairScore f (nearForce χ δ σ N) t a b ∂markLaw f t) hmean
  have hc := centre_kernel_split (markLaw f t) (pairScore f (nearForce χ δ σ N) t)
    (pairScore_symm f _ (nearForce_odd χ δ σ N) t) (Z i) (Z j)
  have hcent : |centredScore f (nearForce χ δ σ N) t (Z i) (Z j)| ≤
      |pairScore f (nearForce χ δ σ N) t (Z i) (Z j)| +3*|Cc| *R := by
    have h1 := (hmean (Z i)).trans (mul_le_mul_of_nonneg_right (le_abs_self Cc) hR)
    have h2 := (hmean (Z j)).trans (mul_le_mul_of_nonneg_right (le_abs_self Cc) hR)
    have h3 := hm2.trans (mul_le_mul_of_nonneg_right (le_abs_self Cc) hR)
    change |centredScore f (nearForce χ δ σ N) t (Z i) (Z j)| ≤ _
    change |centredScore f (nearForce χ δ σ N) t (Z i) (Z j)| ≤ _ at hc
    linarith only [hc,h1,h2,h3]
  have hc' := mul_le_mul_of_nonneg_left hcent hq
  have hcr : q*(3*|Cc| *R)≤3*|Cc| *R := mul_le_of_le_one_left (by positivity) hq1
  have hX : Cdata*(F*w)≤(4*|Cdata| +3*|Cc| +1)*(F*(A+w)) := by
    apply (mul_le_mul_of_nonneg_right (show Cdata≤4*|Cdata| +3*|Cc| +1 by linarith [le_abs_self Cdata,abs_nonneg Cdata,abs_nonneg Cc]) (mul_nonneg hf0 hw)).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hA]) hf0) (by positivity)
  have hY : Cdata*(4*A^2)≤(4*|Cdata| +3*|Cc| +1)*A^2 := by
    rw [show Cdata*(4*A^2)=4*Cdata*A^2 by ring]
    exact mul_le_mul_of_nonneg_right (show 4*Cdata≤4*|Cdata| +3*|Cc| +1 by linarith [le_abs_self Cdata,abs_nonneg Cc]) (sq_nonneg A)
  have hZ := mul_le_mul_of_nonneg_right (show 3*|Cc|≤4*|Cdata| +3*|Cc| +1 by linarith [abs_nonneg Cdata]) hR
  change q*|centredScore f (nearForce χ δ σ N) t (Z i) (Z j)|≤(4*|Cdata| +3*|Cc| +1)*(A^2+R+F*(A+w))
  nlinarith only [hraw,hc',hcr,hX,hY,hZ]

/-- A nonnegative pair cost is bounded by the sum of all component
costs indexed by omitted labels. Repeated components only overcount. -/
theorem near_pair_cover {N : ℕ} (O : Finset (Fin N)) (J : Fin N→Finset (Fin N))
    (g H : Fin N→Fin N→ℝ)
    (hH : ∀ i j,0≤H i j)
    (hcover : ∀ i j,i<j → g i j≤0 ∨ (∃ k∈O,i∈J k ∧ j∈J k ∧ g i j≤H i j)) :
    (∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>i<j),g i j)≤
      ∑ k∈O,∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),H i j := by
  let W := fun k i j=>if i∈J k ∧ j∈J k then H i j else 0
  have hW (k i j : Fin N) : 0≤W k i j := by unfold W;split_ifs <;> first | exact hH i j | exact le_rfl
  have h (i j : Fin N) (hij : i<j) : g i j≤∑ k∈O,W k i j := by
    rcases hcover i j hij with h0 | ⟨k,hk,hi,hj,hg⟩
    · exact h0.trans (Finset.sum_nonneg fun k _=>hW k i j)
    · exact hg.trans ((show W k i j=H i j by simp [W,hi,hj]).ge.trans (Finset.single_le_sum (fun l _=>hW l i j) hk))
  calc
    _ ≤ ∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>i<j),∑ k∈O,W k i j :=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j hj=>h i j (Finset.mem_filter.mp hj).2
    _ = ∑ i : Fin N,∑ k∈O,∑ j∈Finset.univ.filter (fun j=>i<j),W k i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k∈O,∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>i<j),W k i j := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [sum_finset_eq_indicator (J k)]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈J k
      · simp only [hi,if_true, W,true_and]
        rw [sum_finset_eq_indicator]
        simp only [Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and]
        rw [sum_finset_eq_indicator (J k)]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h1 : i<j <;> by_cases h2 : j∈J k <;> simp [h1,h2]
      · simp [W,hi]

/-- Abstract composition avoids reduction of the centred integral kernel in
the continuity tactic. The same argument is in PrimitiveRegularity.lean. -/
private theorem near_observable_along {a b : ℝ} (Q : Set ℝ)
    (U : ℝ→Phase→Phase→ℝ)
    (hU : ContinuousOn (fun q : ℝ × Phase × Phase=>U q.1 q.2.1 q.2.2) (Q ×ˢ (univ ×ˢ univ)))
    (X Y : ℝ→Phase) (hX : ContinuousOn X (Icc a b)) (hY : ContinuousOn Y (Icc a b))
    (hQ : Icc a b⊆Q) :
    ContinuousOn (fun u=>U u (X u) (Y u)) (Icc a b) := by
  have hmap : ContinuousOn (fun u : ℝ=>(u,X u,Y u)) (Icc a b) :=
    continuousOn_id.prodMk (hX.prodMk hY)
  exact hU.comp hmap (fun u hu=>⟨hQ hu,mem_univ _,mem_univ _⟩)

set_option maxHeartbeats 1500000 in
/-- IP3-6. A remaining near pair belongs to a small component containing
an omitted label. We pay once for each omitted small label, allowing repeated
components. The absolute centring price is integrated on the same components. -/
theorem near_slice_integral (δ σ T pad Cdata cdata Cc C₃ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (tuning : StepTuning) (ht : tuning.Valid) (K₃ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ → s.tuning = tuning → s.f = f →
      ∀ S : Finset (Fin N), GeometricStepOutput s S C₃ K₃ → s.b ≤ T → s.a ≤ s.b → s.b - s.a ≤ stepLength tuning N →
      (∀ t ∈ Icc s.a s.b, (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t| ≤ Cc*radiusR δ N)) →
        charge N * ∫ u in Icc s.a s.b, ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
            |centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)| else 0) ≤
        ((N-S.card:ℕ):ℝ)*C*logScale N^K*((scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N) := by
  let M := 4*|Cdata| +3*|Cc| +1
  let C := M*(tuning.sizeC^2+|C₃| +1)
  have hM : 0<M := by unfold M;positivity
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,hC,K₃+2,2,?_⟩
  intro f hf N _ hN s hs hδs hσs hts hfs S hgeom hbT hab hlen hmean
  let D := spacingD N
  let A := scatterS δ N
  let R := radiusR δ N
  let L := logScale N
  let d := stepSide tuning N
  let q := charge N
  let X := physical s
  let J := componentLabels X s.a s.b d
  let big := largeLabels tuning X s.a s.b
  let O := (Finset.univ \ S).filter (fun i=>i∉big)
  let W := fun u i j=>physicalPairForce δ σ (X u) i j*(A+pairSpeed (X u) i j)
  let H := fun u i j=>M*(A^2+R+W u i j)
  let G := fun u i j=>if ¬excludedPair tuning s S i j ∧ ‖(X u i).1-(X u j).1‖<d then
      |centredScore f (nearForce χ δ σ N) u (X u i) (X u j)| else 0
  have hD : 0<D := spacingD_pos (by omega)
  have hD1 : D≤1 := by
    unfold D spacingD
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤N by omega)) (by norm_num)
  have hA : 0≤A := Real.sqrt_nonneg _
  have hR : 0≤R := (radiusR_pos (by omega)).le
  have hL : 1≤L := StepRest.step_logScale_one_le hN
  have hL0 : 0≤L := by linarith
  have hd : 0<d := mul_pos ht.1 hD
  have hq : 0≤q := by unfold q charge;positivity
  have hℓ : s.b-s.a≤D := hlen.trans ((mul_le_of_le_one_left hd.le ht.2.2.2.1).trans (mul_le_of_le_one_left hD.le ht.2.1))
  have hℓ1 : s.b-s.a≤1 := hℓ.trans hD1
  have htime : Icc s.a s.b⊆Icc 0 T := fun u hu=>⟨hs.2.2.2.2.2.2.2.2.2.1.1.trans hu.1,hu.2.trans hbT⟩
  have hW (u : ℝ) (i j : Fin N) : 0≤W u i j := by unfold W physicalPairForce charge pairSpeed;positivity
  have hH (u : ℝ) (i j : Fin N) : 0≤H u i j := mul_nonneg hM.le (add_nonneg (add_nonneg (sq_nonneg _) hR) (hW u i j))
  have hcover (u : ℝ) (hu : u∈Icc s.a s.b) (i j : Fin N) (hij : i<j) :
      q*G u i j≤0 ∨ ∃ k∈O,i∈J k ∧ j∈J k ∧ q*G u i j≤H u i j := by
    by_cases h : ¬excludedPair tuning s S i j ∧ ‖(X u i).1-(X u j).1‖<d
    · right
      have hc : sameComponent X s.a s.b d i j := by
        by_contra hn
        exact (not_le_of_gt h.2) (separation_of_not_same X _ _ _ hd i j hn u hu)
      have hj : j∈J i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
      have hiJ : i∈J i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sameComponent_equiv X _ _ _).refl i⟩
      have hni : i∉big := fun hi=>h.1 (Or.inr ⟨hi,hj⟩)
      have hnj : j∉big := fun hj=>hni (StepRest.largeLabels_whole tuning X s.a s.b j hj i ((sameComponent_equiv X _ _ _).symm hc))
      have hcost : q*G u i j≤H u i j := by
        unfold G;rw [if_pos h]
        exact near_slice_pair_price δ σ T pad Cdata cdata Cc χ hχ (by linarith) N hN f hf u (htime hu) (X u) i j (hmean u hu)
      by_cases hi : i∈S
      · have hjS : j∉S := fun hjS=>h.1 (Or.inl ⟨hi,hjS⟩)
        refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hjS⟩,hnj⟩,?_⟩
        change i∈componentLabels X s.a s.b d j ∧ j∈componentLabels X s.a s.b d j ∧ _
        rw [← StepRest.componentLabels_eq X s.a s.b d i j hc]
        exact ⟨hiJ,hj,hcost⟩
      · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,hni⟩,hiJ,hj,hcost⟩
    · left
      simp [G,h]
  have hpoint (u : ℝ) (hu : u∈Icc s.a s.b) :
      q*(∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>i<j),G u i j)≤
      ∑ k∈O,∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),H u i j := by
    simp_rw [Finset.mul_sum]
    exact near_pair_cover O J (fun i j=>q*G u i j) (H u) (hH u) (fun i j hij=>hcover u hu i j hij)
  have hX : Continuous X := by unfold X physical; exact particleFlow_cont_all _ _ _
  have hXi (i : Fin N) : Continuous (fun u=>X u i) := (continuous_apply i).comp hX
  have hWc (i j : Fin N) : Continuous (fun u=>W u i j) := by
    unfold W
    have hcF : Continuous (fun u=>physicalPairForce δ σ (X u) i j) := by
      unfold physicalPairForce
      exact continuous_const.mul (((coreForce_bound (RepulsiveChaos.coreRadius_pos (by omega) δ) hσ (by linarith)).1.comp
        ((continuous_fst.comp (hXi i)).sub (continuous_fst.comp (hXi j)))).norm)
    apply hcF.mul
    apply continuous_const.add
    unfold pairSpeed
    exact ((continuous_snd.comp (hXi i)).sub (continuous_snd.comp (hXi j))).norm
  have hHc (i j : Fin N) : Continuous (fun u=>H u i j) := continuous_const.mul (continuous_const.add (hWc i j))
  have hGc (i j : Fin N) : IntegrableOn (fun u=>G u i j) (Icc s.a s.b) := by
    -- Same checked near-score continuity argument, with the minimal upstream
    -- imports (avoid rebuilding the full transported primitive chain here).
    obtain ⟨hK,hOdd,Bk,hBk,hBound⟩ := nearForce_properties δ σ χ hχ N (by omega) hδ hσ (by linarith)
    have hjoint : ContinuousOn (fun q : ℝ × Phase × Phase=>centredScore f (nearForce χ δ σ N) q.1 q.2.1 q.2.2)
        (Icc 0 T ×ˢ (univ ×ˢ univ)) :=
      (tp_centredScore_jointCont hf hK hOdd hBound hBk).mono (fun q hq=>⟨stop_padded hf hq.1,hq.2⟩)
    have hc := near_observable_along (Icc 0 T) (centredScore f (nearForce χ δ σ N)) hjoint
      (fun u=>X u i) (fun u=>X u j) (hXi i).continuousOn (hXi j).continuousOn htime
    have hi : IntegrableOn (fun u=>|centredScore f (nearForce χ δ σ N) u (X u i) (X u j)|) (Icc s.a s.b) := hc.integrableOn_Icc.abs
    let B : Set ℝ := {u | ¬excludedPair tuning s S i j ∧ ‖(X u i).1-(X u j).1‖<d}
    have hB : MeasurableSet B := by
      by_cases he : excludedPair tuning s S i j
      · have : B=∅ := by ext u;simp [B,he]
        rw [this];exact MeasurableSet.empty
      · have : B={u | ‖(X u i).1-(X u j).1‖<d} := by ext u;simp [B,he]
        rw [this]
        exact (isOpen_lt (((continuous_fst.comp (hXi i)).sub (continuous_fst.comp (hXi j))).norm) continuous_const).measurableSet
    have he : (fun u=>G u i j)= B.indicator (fun u=>|centredScore f (nearForce χ δ σ N) u (X u i) (X u j)|) := by
      funext u
      simp only [G,B,Set.indicator_apply,Set.mem_setOf_eq]
    rw [he]
    exact hi.indicator hB
  have hGi : IntegrableOn (fun u=>q*(∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>i<j),G u i j)) (Icc s.a s.b) :=
    (integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hGc i j).const_mul q
  have hJint (k : Fin N) : IntegrableOn (fun u=>∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),H u i j) (Icc s.a s.b) :=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>(hHc i j).continuousOn.integrableOn_Icc
  have hAll := setIntegral_mono_on hGi (integrable_finsetSum O fun k _=>hJint k) measurableSet_Icc hpoint
  rw [integral_const_mul,integral_finsetSum O (fun k _=>hJint k)] at hAll
  have hComponent (k : Fin N) (hk : k∈O) :
      (∫ u in Icc s.a s.b,∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),H u i j)≤
      C*L^(K₃+2)*(A^2+A*D+D*R) := by
    have hn : k∉big := (Finset.mem_filter.mp hk).2
    have hn' : ¬tuning.sizeC*L < (componentSize X s.a s.b d k:ℝ) := by
      intro h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hcard : ((J k).card:ℝ)≤tuning.sizeC*L := by
      refine (show ((J k).card:ℝ)≤(componentSize X s.a s.b d k:ℝ) by
        unfold J componentSize;exact_mod_cast (Nat.le_add_right _ _)).trans (le_of_not_gt hn')
    have hGeomW := hgeom.2.2.2.2.2 k (by simpa [big,X,hts] using hn)
    have hWork : (∫ u in Icc s.a s.b,∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),W u i j) ≤ C₃*L^K₃*(A^2+A*D) := by
      simpa only [J,X,d,W,L,A,D,← hδs,← hσs,← hts] using hGeomW
    let V := fun u=>∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),W u i j
    let K0 := (tuning.sizeC*L)^2*(A^2+R)
    have hV : IntegrableOn V (Icc s.a s.b) := integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>(hWc i j).continuousOn.integrableOn_Icc
    have hK0 : 0≤K0 := by unfold K0;positivity
    have hPt (u : ℝ) (_ : u∈Icc s.a s.b) : (∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),H u i j) ≤ M*(K0+V u) := by
      have he : (∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),H u i j) =
          M*((∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),(A^2+R))+V u) := by
        unfold H V
        simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
      rw [he]
      apply mul_le_mul_of_nonneg_left _ hM.le
      apply add_le_add _ le_rfl
      have h0 : 0≤A^2+R := by positivity
      calc
        (∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),(A^2+R)) ≤ (∑ i∈J k,∑ j∈J k,(A^2+R)) := by
          apply Finset.sum_le_sum
          intro i _
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j=>i<j) (J k)) (fun _ _ _=>h0)
        _ = ((J k).card:ℝ)^2*(A^2+R) := by simp only [Finset.sum_const,nsmul_eq_mul];ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) h0
    have hKi : IntegrableOn (fun _ : ℝ=>K0) (Icc s.a s.b) := integrableOn_const
    have hh := setIntegral_mono_on (hJint k) ((hKi.add hV).const_mul M) measurableSet_Icc hPt
    rw [integral_const_mul] at hh
    change (∫ u in Icc s.a s.b,∑ i∈J k,∑ j∈(J k).filter (fun j=>i<j),H u i j) ≤ M*(∫ u in Icc s.a s.b,K0+V u) at hh
    rw [integral_add hKi hV,setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul] at hh
    have h1 : (s.b-s.a)*A^2≤A^2 := mul_le_of_le_one_left (by positivity) hℓ1
    have h2 := mul_le_mul_of_nonneg_right hℓ hR
    have h3 : (s.b-s.a)*K0≤tuning.sizeC^2*L^2*(A^2+D*R) := by
      unfold K0
      calc _ = tuning.sizeC^2*L^2*((s.b-s.a)*A^2+(s.b-s.a)*R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    have h4 : (∫ u in Icc s.a s.b,V u)≤|C₃| *L^K₃*(A^2+A*D) :=
      hWork.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity))
    let B := A^2+A*D+D*R
    have hB : 0≤B := by unfold B;positivity
    have hL2 : L^2≤L^(K₃+2) := pow_le_pow_right₀ hL (by omega)
    have hLK : L^K₃≤L^(K₃+2) := pow_le_pow_right₀ hL (by omega)
    have h5 : tuning.sizeC^2*L^2*(A^2+D*R)≤tuning.sizeC^2*L^(K₃+2)*B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)) (by unfold B; nlinarith [mul_nonneg hA hD.le]) (by positivity) (by positivity)
    have h6 : |C₃| *L^K₃*(A^2+A*D)≤|C₃| *L^(K₃+2)*B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLK (abs_nonneg _)) (by unfold B; nlinarith [mul_nonneg hD.le hR]) (by positivity) (by positivity)
    refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add (h3.trans h5) (h4.trans h6)) hM.le).trans ?_)
    change M*(tuning.sizeC^2*L^(K₃+2)*B+|C₃| *L^(K₃+2)*B)≤C*L^(K₃+2)*B
    unfold C
    nlinarith only [mul_nonneg hM.le (mul_nonneg (show 0≤L^(K₃+2) by positivity) hB)]
  have hO : (O.card:ℝ)≤((N-S.card:ℕ):ℝ) := by
    have hm := Finset.card_le_card (Finset.filter_subset (fun i=>i∉big) (Finset.univ \ S))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin] at hm
    exact_mod_cast hm
  refine hAll.trans ((Finset.sum_le_sum hComponent).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hO (by positivity)).trans_eq (by ring)

end RepulsiveChaos.RestartRest
