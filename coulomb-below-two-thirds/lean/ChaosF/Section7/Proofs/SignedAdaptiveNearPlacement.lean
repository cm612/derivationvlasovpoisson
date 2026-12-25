module
public import ChaosF.Section7.Proofs.SignedSelectedNearEvents
public import ChaosF.Section7.Proofs.SignedSimultaneousTubeTrimming
public import ChaosF.Section7.Proofs.SignedPrescribedCutSet
public import ChaosF.Section7.Proofs.SignedLocalCutPlacement
public import ChaosF.Section7.Proofs.SignedRetainedTreeMass

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1000000 in
/-- Combine retained tree mass, adaptive trimming, and the actual
three near objectives on a common event. Every certified coarse list
admits a receiver cut. No measurability of that list or of the
selection of its cut is required. -/
theorem signed_adaptive_near_placement_event (T pad Cf cf : ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ {F : Pred} {N m : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) 
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (R : ℝ)
    (k₀ : ℕ) (hk₀ : b/rr L ≤ (2:ℝ)^k₀)
    (v : ℕ → ℕ) (hv : ∀ k∈Finset.range (k₀+1),
      2*(R+Cf*L.I.h) ≤ (2:ℝ)^(v k)*(b/(2:ℝ)^k/L.I.h))
    (hsmall : Cf*L.I.h^2 ≤ 1/24)
    (hR : 0 ≤ R)
    (A Λ : ℝ) (hA : 0 ≤ A) (hΛ : 1 ≤ Λ) (hsΛ : L.Ok F Λ)
    (hpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (parent : Fin m → Fin (m+1)) (hpTree : ∀ j, (parent j).val < j.val+1)
    (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (hKtree : ∀ (S : Finset (Fin N)) j i k,
      Measurable (Function.uncurry (signedLocalRetainedEdge (F:=F) L A S (kind j) i k)))
    (n pc ps : ℕ) (hn : 1 ≤ n) (hpc : 0 < pc) (δg : ℝ) (hδg : 0 < δg),
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad)
        (hWin : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ W B p V t : ℝ, 0 ≤ W → 0 ≤ B → 0 < p → 0 < V → 0 < t →
      let r := fun k : ℕ => b/(2:ℝ)^k
      let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
      let J := (Finset.range (k₀+1)).sigma U
      let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
      let q := charge N
      4*(J.card:ℝ)^2*(1600^2*q*l*W*(W*l*b^2+B)) ≤ V →
      let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
      let X := fun z => (Metric.closedBall (0:Phase) R).indicator (signedKernelImpulse F L U₀ z)
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*q*l*b+B*p)))*t/3
      (∀ j∈J, 0 < r j.1 ∧ 0 < j.2 ∧ r j.1 ≤ L.I.h*j.2 ∧
        Real.exp (1+Cf)*δg ≤ 3*r j.1 ∧ Real.exp (1+Cf)*δg ≤ 3*j.2) →
      let M := ∏ j, signedEdgeCost N A K Cf cf (kind j)
      let M₀ := 2*Real.exp 1*(N:ℝ)^(m+1)*M
      let D := 2*(n:ℝ)*(m+1)*(((m:ℝ)+1)*Λ^m)/(pc:ℝ)
      M₀+2*(n:ℝ)*((m:ℝ)+1)*(((m:ℝ)+1)*Λ^m) ≤ W →
      93312*M₀ ≤ W → 2*D ≤ B →
      let tests := signedPhaseGrid δg R R
      let Cc := ↥(tests.powerset.filter fun Q => Q.card≤pc)
      let Cs := ↥((Finset.univ : Finset (Fin N)).powerset.filter fun Q => Q.card≤ps)
      let ν := Measure.pi fun _ : Fin N => μ
      let box := Metric.closedBall (0:Phase) R
      ∀ δ : ℝ≥0∞, δ≠0 → δ≠∞ →
        let M₁ := (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(Real.sqrt 2*σ)+E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p))*δ)
        let M₂ := (2:ℝ≥0∞)^(m+5)*(ENNReal.ofReal (W*(2*σ^2)+(2*p)*E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p)^2)*δ)
        let M₃ := (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(σ^2/p)+E)+
            ENNReal.ofReal (W*((N:ℝ)*p))*δ)
        ∃ G : Set (Config N), MeasurableSet G ∧ ν Gᶜ ≤
            (1+(J.card:ℝ≥0∞)*(Fintype.card Cc:ℝ≥0∞))*ENNReal.ofReal (Real.exp (-(n:ℝ)))+
            (Fintype.card Cs:ℝ≥0∞)*(Fintype.card (J → Cc):ℝ≥0∞)*
              (3*(ENNReal.ofReal (Real.exp (-t))/δ)) ∧
          ∀ Z∈G, (∀ i, ‖Z i‖≤R) → ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          Sᶜ.card≤ps →
          ∃ Q : Set Phase, MeasurableSet Q ∧
            let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
            let f := fun j i k => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) k i
              else signedRetainedEdge (F:=F) L A Z S (kind j) i k
            let w := fun t : Fin (m+1) → Fin N => ∏ j, f j (t (parent j)) (t j.succ)
            let Y := fun t => ∑ j∈Finset.univ \ Finset.univ.image t,
              (rproj p (X (Z (t 0)) (Z j))-∫ u, rproj p (X (Z (t 0)) u) ∂μ)
            let Flag := fun t => ∑ j∈Finset.univ \ Finset.univ.image t, if p < ‖X (Z (t 0)) (Z j)‖ then p else 0
            let Wt := fun t => if Z (t 0)∈Q then 0 else w t
            (∑ t∈I, if Z (t 0)∈Q then w t else 0) ≤ (J.card:ℝ)*(2*(pc:ℝ)*D) ∧
            ENNReal.ofReal (∑ t∈I, Wt t*‖Y t‖) ≤ M₁ ∧
            ENNReal.ofReal (∑ t∈I, Wt t*signedHuber p ‖(2:ℝ) • Y t‖) ≤ M₂ ∧
            ENNReal.ofReal (∑ t∈I, Wt t*Flag t) ≤ M₃ := by
  classical
  obtain ⟨C,u₀,hC,hu₀,hSelect⟩ := signed_selected_near_events T pad Cf cf
  refine ⟨C,u₀,hC,hu₀,?_⟩
  intro F N m L χ hχ P Bs h Λ₀ hL b hb he hd μ hμprob K hK hμ R k₀ hk₀ v hv hsmall hR
    A Λ hA hΛ hsΛ hpad hτsmall hscale parent hpTree kind swap hKtree n pc ps hn hpc δg hδg
  intro ha hWin hr₁ hrh hh₀ hh₁ W B p V t hW hB hp hV ht
  dsimp only
  intro hRate hg hMass hTube hD δ hδ hδtop
  let r := fun k : ℕ => b/(2:ℝ)^k
  let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let J := (Finset.range (k₀+1)).sigma U
  let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
  let tests := signedPhaseGrid δg R R
  let Cc := ↥(tests.powerset.filter fun Q => Q.card≤pc)
  let Cs := ↥((Finset.univ : Finset (Fin N)).powerset.filter fun Q => Q.card≤ps)
  let D := 2*(n:ℝ)*(m+1)*(((m:ℝ)+1)*Λ^m)/(pc:ℝ)
  let M₀ := 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ j, signedEdgeCost N A K Cf cf (kind j))
  have hM₀ : 0≤M₀ := by
    unfold M₀
    have hp : 0≤∏ j, signedEdgeCost N A K Cf cf (kind j) :=
      Finset.prod_nonneg fun j _ => signed_edge_cost_nonneg L P Bs T pad Cf cf A K h hA hK (kind j)
    positivity
  have hh : 0<L.I.h := hd.trans_le hrh
  have hl : 0≤l := by
    unfold l
    have hc := h.env.data.C_pos.le
    have hmc := coarseMassK_nonneg Cf cf hc
    positivity
  let test := fun (j : Sigma (fun _ : ℕ => ℝ)) =>
    signedTubeTest F.E.φ L.I.a L.I.a (L.I.a+L.I.h) (2*(3*r j.1)) (2*(3*j.2))
  have htest (j) (x : Phase) : MeasurableSet (test j x) :=
    signed_tube_test_meas h.env.flow ha hWin (by linarith) x
  obtain ⟨Gm,hGm,hGmp,hGmass⟩ := signed_retained_tree_mass_good L P Bs T pad Cf cf A Λ h hsΛ
    hpad hA (by linarith) hτsmall hscale μ K hK hμ n hn parent hpTree kind swap
  obtain ⟨Gt,hGt,hGtp,hGtrim⟩ := signed_simultaneous_tube_trimming L P Bs T pad Cf cf A h hpad
    Λ hsΛ hΛ hτsmall hscale hA μ K hK hμ parent hpTree kind swap n pc hn hpc δg R R hδg
    J (fun j => 3*r j.1) (fun j => 3*j.2) (fun j hj => by have := (hg j hj).1; positivity)
    (fun j hj => by have := (hg j hj).2.1; positivity) ha hh.le hh₁ hWin
    (hsmall.trans (by norm_num))
    (fun j hj => by linarith [(hg j hj).2.2.1])
    (fun j hj => (hg j hj).2.2.2.1) (fun j hj => (hg j hj).2.2.2.2)
  let Sel := Cs × (J → Cc)
  let getCut := fun (a : Sel) => ⋃ j : J, ⋃ x∈(a.2 j).val, test j.val x
  let w := fun (s : Sel) => signedLocalCutPlacement (F:=F) L A s.1.valᶜ (getCut s)
    parent kind swap (fun _ => 1)
  have hgetCut (s : Sel) : MeasurableSet (getCut s) :=
    MeasurableSet.iUnion fun j => Finset.measurableSet_biUnion _ (fun x _ => htest j.val x)
  have hw s (_ : s∈(Finset.univ : Finset Sel)) t : Measurable (w s t) :=
    signed_local_cut_placement_meas L A s.1.valᶜ (getCut s) (hgetCut s) parent kind swap _ (hKtree _) t
  have hw₀ s (_ : s∈(Finset.univ : Finset Sel)) t z : 0≤w s t z :=
    signed_local_cut_placement_nonneg L A s.1.valᶜ (getCut s) parent kind swap _ (fun _ => zero_le_one) t z
  obtain ⟨Gs,hGs,hGsp,hGsel⟩ := hSelect L χ hχ P Bs h hL b hb he hd μ K hK hμ R k₀ hk₀ v hv hsmall hR
    ha hWin hr₁ hrh hh₀ hh₁ W B p V t hW hB hp hV ht hRate Finset.univ w hw hw₀ δ hδ hδtop
  let G := Gm ∩ Gt ∩ Gs
  refine ⟨G,(hGm.inter hGt).inter hGs,?_,?_⟩
  · unfold G
    rw [compl_inter,compl_inter]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hGmp hGtp)) hGsp) |>.trans_eq ?_
    let ε₀ := ENNReal.ofReal (Real.exp (-(n:ℝ)))
    let ε₁ := ENNReal.ofReal (Real.exp (-t))/δ
    change ε₀+(J.card:ℝ≥0∞)*((tests.powerset.filter fun Q => Q.card≤pc).card:ℝ≥0∞)*ε₀+
      ((Finset.univ : Finset Sel).card:ℝ≥0∞)*(3*ε₁) =
      (1+(J.card:ℝ≥0∞)*(Fintype.card Cc:ℝ≥0∞))*ε₀+
      (Fintype.card Cs:ℝ≥0∞)*(Fintype.card (J → Cc):ℝ≥0∞)*(3*ε₁)
    simp only [Sel,Cc,Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,one_mul,add_mul]
  · intro Z hZG hBox S hS hs
    let e := fun j i k => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) k i
      else signedRetainedEdge (F:=F) L A Z S (kind j) i k
    let Wt := fun (t : Fin (m+1) → Fin N) => ∏ j, e j (t (parent j)) (t j.succ)
    let Lb := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let π := fun i => ∑ t : Fin (m+1) → Fin N, if t 0=i ∧ Function.Injective t then Wt t else 0
    obtain ⟨q,hq,hqMass,hqTube⟩ := hGtrim Z hZG.1.2 S hS (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    let exc := J.biUnion (fun j => (q j).biUnion fun x => Finset.univ.filter fun i => Z i∈test j x)
    let a : Sel := (⟨Sᶜ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hs⟩⟩,fun j =>
      ⟨q j.val,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hq j.val j.property).1,(hq j.val j.property).2.le⟩⟩)
    let Q := getCut a
    have haS : a.1.valᶜ=S := compl_compl _
    have hexc (i) : i∈exc ↔ Z i∈Q := by
      simp only [exc,Q,getCut,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,mem_iUnion]
      constructor
      · rintro ⟨j,hj,x,hx,hz⟩; exact ⟨⟨j,hj⟩,x,hx,hz⟩
      · rintro ⟨j,x,hx,hz⟩; exact ⟨j.val,j.property,x,hx,hz⟩
    have hZwt (t) : w a t (Z ∘ t) = if Z (t 0)∈Q then 0 else Wt t := by
      unfold w
      rw [signed_local_cut_placement_eq,haS]
      simp [Q,Wt,e]
    have hpos (t) : 0≤Wt t := by
      apply Finset.prod_nonneg
      intro j _
      have hk := (signed_retained_edge_rows L P Bs T pad Cf cf A Λ h (signed_suffix_subset hsΛ)
        Z S hS (by linarith) (kind j)).1
      unfold e
      split_ifs <;> apply hk
    let π' := fun i => ∑ t∈Lb, if t 0=i then w a t (Z ∘ t) else 0
    have hπ (i) : π i = ∑ t∈Lb, if t 0=i then Wt t else 0 := by
      unfold π Lb
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : Function.Injective t <;> simp [ht]
    have hπ' (i) : π' i = if i∈exc then 0 else π i := by
      unfold π'
      rw [hπ]
      by_cases hi : i∈exc
      · rw [if_pos hi]
        apply Finset.sum_eq_zero
        intro t _
        by_cases ht : t 0=i
        · simp [ht,hZwt,(hexc i).mp hi]
        · simp [ht]
      · rw [if_neg hi]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t 0=i
        · simp [ht,hZwt,show Z i∉Q from fun hz => hi ((hexc i).mpr hz)]
        · simp [ht]
    have hπ₀ (i) : 0≤π i := by
      rw [hπ]
      apply Finset.sum_nonneg
      intro t _
      split_ifs <;> simp [hpos]
    have hM' : (∑ i, π i) ≤ W := by
      have he : (∑ i, π i) = ∑ t : Fin (m+1) → Fin N, if Function.Injective t then Wt t else 0 := by
        unfold π
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : Function.Injective t <;> simp [ht]
      rw [he]
      have hm₀ := hGmass Z hZG.1.1 S hS (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
      have hm₁ : (∑ t : Fin (m+1) → Fin N, if Function.Injective t then Wt t else 0) ≤
          M₀+2*(n:ℝ)*((m:ℝ)+1)*(((m:ℝ)+1)*Λ^m) := by
        simpa only [one_mul,Wt,e,M₀,mul_assoc] using hm₀
      exact hm₁.trans hMass
    have hPr (g : Finset (Fin N)) : (∑ i∈g, π' i) = ∑ i∈g \ exc, π i := by
      simp_rw [hπ']
      have he : g \ exc = g.filter (fun i => i∉exc) := by ext i; simp
      rw [he,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈exc <;> simp [hi]
    have hGeom j (hj : j∈J) z (hz : ‖z‖≤R) :
        (∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
          ‖(F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a z).1‖≤3*r j.1 ∧
          ‖(F.E.φ t L.I.a (Z i)).2-(F.E.φ t L.I.a z).2‖≤3*j.2), π' i) ≤
        W*(l*(r j.1)^2*j.2*min 1 (j.2^3))+B := by
      rw [hPr]
      have htr := hqTube j hj z ((norm_fst_le z).trans hz) ((norm_snd_le z).trans hz)
      refine le_trans (b:=2*(M₀*(l*(2*(3*r j.1))^2*(2*(3*j.2))*min 1 ((2*(3*j.2))^3))+D)) ?_ ?_
      · simp only [one_mul] at htr
        simp_rw [norm_sub_rev (a := (F.E.φ _ L.I.a z).1),norm_sub_rev (a := (F.E.φ _ L.I.a z).2)] at htr
        refine htr.trans_eq ?_
        unfold M₀ l
        ring
      · have hj' := hg j hj
        have hm := signed_triple_tube_factor (r j.1) j.2 hj'.1.le hj'.2.1.le
        calc
          _ = (2*M₀*l)*((2*(3*r j.1))^2*(2*(3*j.2))*min 1 ((2*(3*j.2))^3))+2*D := by ring
          _ ≤ (2*M₀*l)*(46656*((r j.1)^2*j.2*min 1 (j.2^3)))+2*D :=
            add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl
          _ = (93312*M₀)*(l*(r j.1)^2*j.2*min 1 (j.2^3))+2*D := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hTube
            (by have := hj'.2.1.le; positivity)) hD
    have hπMass : (∑ i, π' i) ≤ W := by
      rw [hPr]
      exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hπ₀ i)).trans hM'
    have hhNear := hGsel Z hZG.2 a (Finset.mem_univ _) ⟨hBox,hπMass,hGeom⟩
    refine ⟨Q,hgetCut a,?_,?_⟩
    · have he : (∑ t∈Lb, if Z (t 0)∈Q then Wt t else 0) = ∑ i∈exc, π i := by
        simp_rw [hπ]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t 0∈exc
        · rw [if_pos ((hexc _).mp ht),Finset.sum_eq_single (t 0)]
          · simp
          · intro i _ hi; simp [hi.symm]
          · simp [ht]
        · rw [if_neg (fun hz => ht ((hexc _).mpr hz)),Finset.sum_eq_zero]
          intro i hi
          have hh : t 0≠i := fun he => ht (he.symm ▸ hi)
          simp [hh]
      change (∑ t∈Lb, if Z (t 0)∈Q then Wt t else 0) ≤ _
      rw [he]
      simpa only [one_mul] using hqMass
    · simpa only [hZwt] using hhNear

end ChaosF.S7
