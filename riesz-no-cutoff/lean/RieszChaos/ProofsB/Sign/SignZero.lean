module

public import RieszChaos.ProofsB.Sign.SignSwitch
public import RieszChaos.ProofsB.Sign.SignReduction

/-!
# The zero-offset (`u = 0`) case of `lemma_sign` for arbitrary block count

Chain statements:

* `integral_prod_eq_prod_of_disjoint`: factorization of a product of functions
  depending on pairwise disjoint label sets under an i.i.d. product law;
* `signBlock_value_zero_pair_eq`, `signBlock_value_zero_triple_eq` and the
  dependence of zero-offset block values on the block's label set;
* `initial_triple_integral_le`: the `r = 1` triple-block zero-offset bound;
* `lemma_sign_zero_offsets`: the frozen `lemma_sign` estimate for arbitrary
  `r ≤ 64` at zero offsets.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

private lemma integral_mul_eq_mul_integral_of_disjoint
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S T : Finset ι} (hST : Disjoint S T)
    {F G : (ι → Phase) → ℝ}
    (hF : ∀ Z Z', (∀ k ∈ S, Z k = Z' k) → F Z = F Z')
    (hG : ∀ Z Z', (∀ k ∈ T, Z k = Z' k) → G Z = G Z') :
    ∫ Z : ι → Phase, F Z * G Z ∂(Measure.pi fun _ : ι => μ) =
      (∫ Z : ι → Phase, F Z ∂(Measure.pi fun _ : ι => μ)) *
        (∫ Z : ι → Phase, G Z ∂(Measure.pi fun _ : ι => μ)) := by
  classical
  let p : ι → Prop := fun k => k ∈ S
  letI : DecidablePred p := fun k => Classical.propDecidable (p k)
  letI : Fintype (Subtype p) := Subtype.fintype p
  letI : Fintype (Subtype (fun k => ¬ p k)) := Subtype.fintype _
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Phase) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  let F' : ((i : Subtype p) → Phase) → ℝ := fun x => F (e.symm (x, fun _ => 0))
  let G' : ((i : { i // ¬ p i }) → Phase) → ℝ := fun y => G (e.symm (fun _ => 0, y))
  have hF' : ∀ Z : ι → Phase, F' (e Z).1 = F Z := by
    intro Z
    apply hF
    intro k hk
    have hp : p k := hk
    have hsymm := Equiv.piEquivPiSubtypeProd_symm_apply p (fun _ : ι => Phase) ((e Z).1, fun _ => 0) k
    have he1 : (e Z).1 = fun x : Subtype p => Z x := rfl
    change (Equiv.piEquivPiSubtypeProd p (fun _ : ι => Phase)).symm ((e Z).1, fun _ => 0) k = Z k
    rw [hsymm, dif_pos hp, he1]
  have hG' : ∀ Z : ι → Phase, G' (e Z).2 = G Z := by
    intro Z
    apply hG
    intro k hk
    have hnp : ¬ p k := by
      intro hpk
      exact Finset.disjoint_left.mp hST hpk hk
    have hsymm := Equiv.piEquivPiSubtypeProd_symm_apply p (fun _ : ι => Phase) ((fun _ => 0), (e Z).2) k
    have he2 : (e Z).2 = fun x : { i // ¬ p i } => Z x := rfl
    change (Equiv.piEquivPiSubtypeProd p (fun _ : ι => Phase)).symm ((fun _ => 0), (e Z).2) k = Z k
    rw [hsymm, dif_neg hnp, he2]
  have hFG : ∀ Z : ι → Phase, F Z * G Z = F' (e Z).1 * G' (e Z).2 := by
    intro Z
    rw [hF' Z, hG' Z]
  have hIntFG : (∫ Z : ι → Phase, F Z * G Z ∂(Measure.pi fun _ : ι => μ)) =
      ∫ q : ((i : Subtype p) → Phase) × ((i : { i // ¬ p i }) → Phase),
        F' q.1 * G' q.2
        ∂((Measure.pi fun _ : Subtype p => μ).prod
          (Measure.pi fun _ : { i // ¬ p i } => μ)) := by
    have hcomp : (fun Z => F Z * G Z) =
        fun Z => (fun q : ((i : Subtype p) → Phase) × ((i : { i // ¬ p i }) → Phase) =>
          F' q.1 * G' q.2) (e Z) := by
      funext Z; simpa only using hFG Z
    rw [hcomp, hmp.integral_comp' (fun q : ((i : Subtype p) → Phase) ×
      ((i : { i // ¬ p i }) → Phase) => F' q.1 * G' q.2)]
  have hIntF : (∫ Z : ι → Phase, F Z ∂(Measure.pi fun _ : ι => μ)) =
      ∫ x : ((i : Subtype p) → Phase), F' x
        ∂(Measure.pi fun _ : Subtype p => μ) := by
    have hcomp : (fun Z => F Z) =
        fun Z => (fun q : ((i : Subtype p) → Phase) × ((i : { i // ¬ p i }) → Phase) =>
          F' q.1) (e Z) := by
      funext Z; simpa only using (hF' Z).symm
    rw [hcomp, hmp.integral_comp' (fun q : ((i : Subtype p) → Phase) ×
      ((i : { i // ¬ p i }) → Phase) => F' q.1)]
    rw [integral_fun_fst]
    have h1 : (Measure.pi fun _ : { i // ¬ p i } => μ).real Set.univ = 1 := by
      haveI : IsProbabilityMeasure (Measure.pi fun _ : { i // ¬ p i } => μ) := inferInstance
      exact probReal_univ
    rw [h1, one_smul]
  have hIntG : (∫ Z : ι → Phase, G Z ∂(Measure.pi fun _ : ι => μ)) =
      ∫ y : ((i : { i // ¬ p i }) → Phase), G' y
        ∂(Measure.pi fun _ : { i // ¬ p i } => μ) := by
    have hcomp : (fun Z => G Z) =
        fun Z => (fun q : ((i : Subtype p) → Phase) × ((i : { i // ¬ p i }) → Phase) =>
          G' q.2) (e Z) := by
      funext Z; simpa only using (hG' Z).symm
    rw [hcomp, hmp.integral_comp' (fun q : ((i : Subtype p) → Phase) ×
      ((i : { i // ¬ p i }) → Phase) => G' q.2)]
    rw [integral_fun_snd]
    have h1 : (Measure.pi fun _ : Subtype p => μ).real Set.univ = 1 := by
      haveI : IsProbabilityMeasure (Measure.pi fun _ : Subtype p => μ) := inferInstance
      exact probReal_univ
    rw [h1, one_smul]
  rw [hIntFG, integral_prod_mul, ← hIntF, ← hIntG]

lemma integral_prod_eq_prod_of_disjoint
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {r : ℕ} (S : Fin r → Finset ι)
    (hdisj : Pairwise fun e₁ e₂ => Disjoint (S e₁) (S e₂))
    (F : Fin r → (ι → Phase) → ℝ)
    (hF : ∀ e, ∀ Z Z' : ι → Phase,
      (∀ k ∈ S e, Z k = Z' k) → F e Z = F e Z') :
    ∫ Z : ι → Phase, (∏ e : Fin r, F e Z) ∂(Measure.pi fun _ : ι => μ) =
      ∏ e : Fin r, ∫ Z : ι → Phase, F e Z ∂(Measure.pi fun _ : ι => μ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      let T : Finset ι := Finset.univ.biUnion (fun e : Fin r => S e.castSucc)
      have hdisjT : Disjoint (S (Fin.last r)) T := by
        rw [Finset.disjoint_biUnion_right]
        intro e _
        exact hdisj (Fin.castSucc_ne_last e).symm
      let G : (ι → Phase) → ℝ := fun Z => ∏ e : Fin r, F e.castSucc Z
      have hG : ∀ Z Z' : ι → Phase,
          (∀ k ∈ T, Z k = Z' k) → G Z = G Z' := by
        intro Z Z' h
        apply Finset.prod_congr rfl
        intro e _
        apply hF e.castSucc
        intro k hk
        exact h k (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hk⟩)
      have hlast : ∀ Z Z' : ι → Phase,
          (∀ k ∈ S (Fin.last r), Z k = Z' k) → F (Fin.last r) Z = F (Fin.last r) Z' :=
        hF (Fin.last r)
      have hsplit := integral_mul_eq_mul_integral_of_disjoint
        (μ := μ) (S := S (Fin.last r)) (T := T) hdisjT hlast hG
      have hprod : ∀ Z : ι → Phase,
          (∏ e : Fin (r + 1), F e Z) = F (Fin.last r) Z * G Z := by
        intro Z
        rw [Fin.prod_univ_castSucc, mul_comm]
      calc ∫ Z : ι → Phase, (∏ e : Fin (r + 1), F e Z) ∂(Measure.pi fun _ : ι => μ)
          = ∫ Z : ι → Phase, F (Fin.last r) Z * G Z ∂(Measure.pi fun _ : ι => μ) := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall hprod
        _ = (∫ Z : ι → Phase, F (Fin.last r) Z ∂(Measure.pi fun _ : ι => μ)) *
              (∫ Z : ι → Phase, G Z ∂(Measure.pi fun _ : ι => μ)) := hsplit
        _ = (∫ Z : ι → Phase, F (Fin.last r) Z ∂(Measure.pi fun _ : ι => μ)) *
              (∏ e : Fin r, ∫ Z : ι → Phase, F e.castSucc Z ∂(Measure.pi fun _ : ι => μ)) := by
              congr 1
              apply ih (fun e => S e.castSucc)
              · intro e₁ e₂ hne
                exact hdisj (fun h => hne (Fin.castSucc_inj.mp h))
              · intro e
                exact hF e.castSucc
        _ = ∏ e : Fin (r + 1), ∫ Z : ι → Phase, F e Z ∂(Measure.pi fun _ : ι => μ) := by
              rw [Fin.prod_univ_castSucc, mul_comm]

lemma signBlock_value_zero_pair_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (row : ScalesRow) {χ : ℝ → ℝ} (n : ℕ) {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (Z : Config N) :
    SignBlock.value row χ flow n (SignBlock.pair i j hij) s 0 Z =
      initialPairL α χ row N f s (Z i) (Z j) :=
  signBlock_value_pair_zero hs row (χ := χ) n i j hij Z

lemma signBlock_value_zero_triple_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (row : ScalesRow) {χ : ℝ → ℝ} (n : ℕ) {N : ℕ}
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (Θ : Phase → Phase → ℝ) (Z : Config N) :
    SignBlock.value row χ flow n (SignBlock.triple i j k hij hik hjk Θ) s 0 Z =
      Θ (Z i) (Z k) * initialPairL α χ row N f s (Z i) (Z j) := by
  simp [SignBlock.value, predictionL_zero_eq_initialPairL (flow := flow) hs row (χ := χ) n i j Z]

private lemma integral_triple_condition {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {N : ℕ} (hN : 1 ≤ N)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {Θ L : Phase → Phase → ℝ}
    (hΘ_meas : Measurable (Function.uncurry Θ))
    (hL_meas : Measurable (Function.uncurry L))
    (hΘ_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z', |Θ z z'| ≤ C)
    (hL_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z', |L z z'| ≤ C) :
    ∫ Z : Config N, Θ (Z i) (Z k) * L (Z i) (Z j) ∂(productLaw f s N)
      = ∫ zi : Phase, f s zi *
          ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
           (∫ zj : Phase, f s zj * L zi zj ∂volume)) ∂volume := by
  classical
  let μ : Measure Phase := oneParticleMeasure (f s)
  haveI hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_oneParticleMeasure_of_strongProfile hα hf hs
  have hN0 : N ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase) i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) i
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (show j ≠ i from Ne.symm hij)
  obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (show k ≠ i from Ne.symm hik)
  have hjk' : j' ≠ k' := by
    intro h
    apply hjk
    rw [← hj', ← hk', h]
  let F : Phase × (Fin m → Phase) → ℝ := fun q => Θ q.1 (q.2 k') * L q.1 (q.2 j')
  have hF_bdd : ∃ CF : ℝ, 0 ≤ CF ∧ ∀ q, |F q| ≤ CF := by
    obtain ⟨CΘ, hCΘ0, hCΘ⟩ := hΘ_bdd
    obtain ⟨CL, hCL0, hCL⟩ := hL_bdd
    refine ⟨CΘ * CL, mul_nonneg hCΘ0 hCL0, fun q => ?_⟩
    dsimp [F]
    rw [abs_mul]
    have h1 := hCΘ q.1 (q.2 k')
    have h2 := hCL q.1 (q.2 j')
    nlinarith [abs_nonneg (Θ q.1 (q.2 k')), abs_nonneg (L q.1 (q.2 j'))]
  have hF_meas : Measurable F := by
    have hk_meas : Measurable (fun q : Phase × (Fin m → Phase) => (q.1, q.2 k')) :=
      measurable_fst.prodMk ((measurable_pi_apply k').comp measurable_snd)
    have hj_meas : Measurable (fun q : Phase × (Fin m → Phase) => (q.1, q.2 j')) :=
      measurable_fst.prodMk ((measurable_pi_apply j').comp measurable_snd)
    have hΘk : Measurable (fun q : Phase × (Fin m → Phase) => Θ q.1 (q.2 k')) :=
      hΘ_meas.comp hk_meas
    have hLj : Measurable (fun q : Phase × (Fin m → Phase) => L q.1 (q.2 j')) :=
      hL_meas.comp hj_meas
    exact hΘk.mul hLj
  have hF_int : Integrable F (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    obtain ⟨CF, hCF0, hCF⟩ := hF_bdd
    exact Integrable.of_bound hF_meas.aestronglyMeasurable CF
      (Filter.Eventually.of_forall hCF)
  have hcomp : (fun Z : Config (m + 1) => Θ (Z i) (Z k) * L (Z i) (Z j))
      = fun Z => F (e Z) := by
    funext Z
    simp [F, e, Fin.removeNth_apply, hj', hk']
  have hsplit : ∫ Z : Config (m + 1), Θ (Z i) (Z k) * L (Z i) (Z j)
        ∂(productLaw f s (m + 1))
      = ∫ q : Phase × (Fin m → Phase), F q
          ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    change (∫ Z : Config (m + 1), Θ (Z i) (Z k) * L (Z i) (Z j)
        ∂(Measure.pi fun _ : Fin (m + 1) => μ)) = _
    rw [hcomp]
    exact hmp.integral_comp' F
  have hΘ_slice_meas : ∀ zi : Phase, AEStronglyMeasurable (fun z : Phase => Θ zi z) μ := by
    intro zi
    have hm : Measurable (fun z : Phase => Θ zi z) :=
      hΘ_meas.comp (measurable_const.prodMk measurable_id)
    exact hm.aestronglyMeasurable
  have hL_slice_meas : ∀ zi : Phase, AEStronglyMeasurable (fun z : Phase => L zi z) μ := by
    intro zi
    have hm : Measurable (fun z : Phase => L zi z) :=
      hL_meas.comp (measurable_const.prodMk measurable_id)
    exact hm.aestronglyMeasurable
  have hinner_factor : ∀ zi : Phase,
      ∫ W : Fin m → Phase, F (zi, W) ∂(Measure.pi fun _ : Fin m => μ)
        = (∫ zk : Phase, Θ zi zk ∂μ) * (∫ zj : Phase, L zi zj ∂μ) := by
    intro zi
    let A : (Fin m → Phase) → ℝ := fun W => Θ zi (W k')
    let B : (Fin m → Phase) → ℝ := fun W => L zi (W j')
    have hST : Disjoint ({k'} : Finset (Fin m)) ({j'} : Finset (Fin m)) := by
      rw [Finset.disjoint_singleton]
      exact Ne.symm hjk'
    have hAdep : ∀ W W' : Fin m → Phase,
        (∀ t ∈ ({k'} : Finset (Fin m)), W t = W' t) → A W = A W' := by
      intro W W' h
      dsimp [A]
      congr 1
      exact h k' (by simp)
    have hBdep : ∀ W W' : Fin m → Phase,
        (∀ t ∈ ({j'} : Finset (Fin m)), W t = W' t) → B W = B W' := by
      intro W W' h
      dsimp [B]
      congr 1
      exact h j' (by simp)
    have hfac := integral_mul_eq_mul_integral_of_disjoint
      (μ := μ) hST hAdep hBdep
    have hAeval : ∫ W : Fin m → Phase, A W ∂(Measure.pi fun _ : Fin m => μ)
        = ∫ z : Phase, Θ zi z ∂μ := by
      simpa [A] using integral_comp_eval (μ := fun _ : Fin m => μ) (i := k')
        (f := fun z : Phase => Θ zi z) (hΘ_slice_meas zi)
    have hBeval : ∫ W : Fin m → Phase, B W ∂(Measure.pi fun _ : Fin m => μ)
        = ∫ z : Phase, L zi z ∂μ := by
      simpa [B] using integral_comp_eval (μ := fun _ : Fin m => μ) (i := j')
        (f := fun z : Phase => L zi z) (hL_slice_meas zi)
    have hfac' : ∫ W : Fin m → Phase, A W * B W ∂(Measure.pi fun _ : Fin m => μ)
        = (∫ zk : Phase, Θ zi zk ∂μ) * (∫ zj : Phase, L zi zj ∂μ) := by
      rw [hfac, hAeval, hBeval]
    have hAB : (fun W : Fin m → Phase => F (zi, W)) =
        fun W : Fin m → Phase => A W * B W := by
      funext W; rfl
    rw [hAB]
    exact hfac'
  have hstep : ∫ zi : Phase, ∫ W : Fin m → Phase, F (zi, W)
        ∂(Measure.pi fun _ : Fin m => μ) ∂μ
      = ∫ zi : Phase, (∫ zk : Phase, Θ zi zk ∂μ) * (∫ zj : Phase, L zi zj ∂μ) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hinner_factor
  have hΘ_vol : ∀ zi : Phase,
      ∫ z : Phase, Θ zi z ∂μ = ∫ z : Phase, f s z * Θ zi z ∂volume := by
    intro zi
    have h := RieszChaos.ProofsB.densityPackage_vlasov_integral (α := α) (T := T)
      (f := f) hf.toBaseProfile.toC2 hs (fun z : Phase => Θ zi z)
    simpa [μ, vlasovMeasure, oneParticleMeasure, smul_eq_mul] using h
  have hL_vol : ∀ zi : Phase,
      ∫ z : Phase, L zi z ∂μ = ∫ z : Phase, f s z * L zi z ∂volume := by
    intro zi
    have h := RieszChaos.ProofsB.densityPackage_vlasov_integral (α := α) (T := T)
      (f := f) hf.toBaseProfile.toC2 hs (fun z : Phase => L zi z)
    simpa [μ, vlasovMeasure, oneParticleMeasure, smul_eq_mul] using h
  have hG_eq : ∀ zi : Phase,
      (∫ zk : Phase, Θ zi zk ∂μ) * (∫ zj : Phase, L zi zj ∂μ)
        = (∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
          (∫ zj : Phase, f s zj * L zi zj ∂volume) := by
    intro zi
    rw [hΘ_vol zi, hL_vol zi]
  calc ∫ Z : Config (m + 1), Θ (Z i) (Z k) * L (Z i) (Z j)
          ∂(productLaw f s (m + 1))
      = ∫ q : Phase × (Fin m → Phase), F q
          ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) := hsplit
    _ = ∫ zi : Phase, ∫ W : Fin m → Phase, F (zi, W)
          ∂(Measure.pi fun _ : Fin m => μ) ∂μ := by
        rw [integral_prod F hF_int]
    _ = ∫ zi : Phase, (∫ zk : Phase, Θ zi zk ∂μ) * (∫ zj : Phase, L zi zj ∂μ) ∂μ := hstep
    _ = ∫ zi : Phase, (∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
          (∫ zj : Phase, f s zj * L zi zj ∂volume) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hG_eq
    _ = ∫ zi : Phase, f s zi *
          ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
           (∫ zj : Phase, f s zj * L zi zj ∂volume)) ∂volume := by
        have h := RieszChaos.ProofsB.densityPackage_vlasov_integral (α := α) (T := T)
          (f := f) hf.toBaseProfile.toC2 hs
          (fun zi : Phase => (∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
            (∫ zj : Phase, f s zj * L zi zj ∂volume))
        simpa [μ, vlasovMeasure, oneParticleMeasure, smul_eq_mul] using h

lemma initial_triple_integral_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (K : ℝ), 0 ≤ K →
      ∀ (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
        (Θ : Phase → Phase → ℝ), Measurable (Function.uncurry Θ) →
        (∀ zi zk : Phase, |Θ zi zk| ≤ K * switchS row N zi zk) →
        |∫ Z : Config N,
            Θ (Z i) (Z k) * initialPairL α χ row N f s (Z i) (Z j)
              ∂(productLaw f s N)|
          ≤ C * K * signM row N *
            (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) := by
  obtain ⟨Cs, hCs0, hCs⟩ := switchS_volume_integral_le hf row hrow
  obtain ⟨Cw, hCw0, hCw⟩ := phase_velocity_weight_integral_le hf
  obtain ⟨Cψ, hCψ0, hCψ⟩ := hf.toBaseProfile.score_boundedLipschitz.bounded
  obtain ⟨Lc, hLc0, hLc⟩ := hf.toBaseProfile.score_boundedLipschitz.lipschitz
  obtain ⟨Mρ, hMρ0, hMρ⟩ := exists_vel_integral_abs_f_uniform hf
  obtain ⟨Md, hMd0, hMd⟩ := exists_vel_integral_norm_fderiv_f_uniform hf
  obtain ⟨CV, hCV0, hCV⟩ := integral_abs_predictionPotential_le (α := α) hα hχ hrow
  let Cψ' : ℝ := 2 * Lc
  have hCψ'0 : 0 ≤ Cψ' := by positivity
  let Cpair : ℝ := 3 * (Cψ' * Mρ + 2 * Cψ * Md) * CV
  have hCpair0 : 0 ≤ Cpair := by
    have h1 : 0 ≤ Cψ' * Mρ + 2 * Cψ * Md := by
      have h2 : 0 ≤ Cψ' * Mρ := mul_nonneg hCψ'0 hMρ0
      have h3 : 0 ≤ 2 * Cψ * Md := mul_nonneg (mul_nonneg (by norm_num) hCψ0) hMd0
      linarith
    dsimp [Cpair]
    exact mul_nonneg (mul_nonneg (by norm_num) h1) hCV0
  let C : ℝ := Cs * Cpair * Cw
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg hCs0 hCpair0) hCw0
  refine ⟨C, hC0, ?_⟩
  intro N hN s hs K hK i j k hij hik hjk Θ hΘ_meas hΘ_bound
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hf.hT]⟩
  have hsignM0 : 0 ≤ signM row N := by
    have hsm : 0 < signm row N := lengthScale_pos (row.m : ℝ) hN
    unfold signM
    exact mul_nonneg hsm.le (sq_nonneg _)
  let Rfac : ℝ := signRstar row N ^ (2 + (row.d : ℝ)) / signH row N
  have hRfac0 : 0 ≤ Rfac := by
    dsimp [Rfac]
    exact div_nonneg (Real.rpow_nonneg (signRstar_pos row hN).le _) (signH_pos row hN).le
  have hscore : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Cψ :=
    fun z => hCψ s hsprof z
  have hψvec : ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => velocityScore f s z') z‖ ≤ Cψ' := by
    intro z
    have h := RieszChaos.Proofs.rk_velocityScore_fderiv_bound (hLc s hsprof) hLc0 z
    simpa [Cψ'] using h
  have hψ' : ∀ (kk : Fin 3) (z : Phase),
      ‖fderiv ℝ (fun z' : Phase => (velocityScore f s z' : Fin 3 → ℝ) kk) z‖ ≤ Cψ' :=
    fun kk z => norm_fderiv_velocityScore_coord_le hf hsprof hψvec kk z
  have hMρ_s : ∀ x : Pos, ∫ v : Pos, |f s (x, v)| ∂volume ≤ Mρ :=
    fun x => hMρ s hsprof x
  have hMd_s : ∀ x : Pos, ∫ v : Pos, ‖fderiv ℝ (f s) (x, v)‖ ∂volume ≤ Md :=
    fun x => hMd s hsprof x
  let Lpair : Phase → Phase → ℝ := fun z z' => initialPairL α χ row N f s z z'
  have hLpair_meas : Measurable (Function.uncurry Lpair) := by
    have h := measurable_initialPairL (α := α) (T := T) (f := f) hf hsprof hχ row hN
    have heq : Function.uncurry Lpair =
        fun p : Phase × Phase => initialPairL α χ row N f s p.1 p.2 := by
      funext p; rfl
    rwa [heq]
  have hLpair_bdd : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ z z' : Phase, |Lpair z z'| ≤ Cb := by
    refine ⟨2 * Cψ * (signA row N) ^ (-α), ?_, fun z z' => ?_⟩
    · exact mul_nonneg (by positivity)
        (Real.rpow_nonneg (signA_pos row hN).le _)
    · exact abs_initialPairL_le (α := α) hα hχ hrow hN hCψ0 hscore z z'
  have hΘ_bdd : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ z z' : Phase, |Θ z z'| ≤ Cb := by
    refine ⟨K, hK, fun z z' => ?_⟩
    have hSle : switchS row N z z' ≤ 1 := by
      unfold switchS; split_ifs <;> norm_num
    calc |Θ z z'| ≤ K * switchS row N z z' := hΘ_bound z z'
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hSle hK
      _ = K := mul_one K
  have hcond := integral_triple_condition (α := α) (T := T) (f := f)
    hα hf hsprof hN hij hik hjk hΘ_meas hLpair_meas hΘ_bdd hLpair_bdd
  change |∫ Z : Config N,
      Θ (Z i) (Z k) * Lpair (Z i) (Z j) ∂(productLaw f s N)| ≤ _
  rw [hcond]
  have hA_bound : ∀ zi : Phase,
      |∫ zk : Phase, f s zk * Θ zi zk ∂volume| ≤
        K * Cs * (1 + ‖velocity zi‖) * signM row N := by
    intro zi
    have hSint := (hCs N hN s hs zi).1
    have hSbound := (hCs N hN s hs zi).2
    have hfpos : ∀ z : Phase, 0 < f s z := hf.toBaseProfile.positive s hsprof
    have hmeasure_eq : ∀ zk : Phase,
        |f s zk * Θ zi zk| ≤ K * (f s zk * switchS row N zi zk) := by
      intro zk
      rw [abs_mul, abs_of_pos (hfpos zk)]
      have hΘle := hΘ_bound zi zk
      have h1 : f s zk * |Θ zi zk| ≤ f s zk * (K * switchS row N zi zk) :=
        mul_le_mul_of_nonneg_left hΘle (hfpos zk).le
      calc f s zk * |Θ zi zk| ≤ f s zk * (K * switchS row N zi zk) := h1
        _ = K * (f s zk * switchS row N zi zk) := by ring
    have hmeas_fΘ : AEStronglyMeasurable (fun zk : Phase => f s zk * Θ zi zk) volume := by
      have hfm : Measurable (fun z : Phase => f s z) :=
        (hf.toBaseProfile.toC2.contDiff_two s hsprof).continuous.measurable
      have hΘs : Measurable (fun zk : Phase => Θ zi zk) :=
        hΘ_meas.comp (measurable_const.prodMk measurable_id)
      exact (hfm.mul hΘs).aestronglyMeasurable
    have hmaj_int : Integrable (fun zk : Phase => K * (f s zk * switchS row N zi zk)) volume :=
      hSint.const_mul K
    have hΘ_int : Integrable (fun zk : Phase => f s zk * Θ zi zk) volume := by
      refine hmaj_int.mono' hmeas_fΘ (Filter.Eventually.of_forall fun zk => ?_)
      simpa [Real.norm_eq_abs] using hmeasure_eq zk
    calc |∫ zk : Phase, f s zk * Θ zi zk ∂volume|
        ≤ ∫ zk : Phase, |f s zk * Θ zi zk| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ zk : Phase, K * (f s zk * switchS row N zi zk) ∂volume :=
          integral_mono hΘ_int.abs hmaj_int hmeasure_eq
      _ = K * ∫ zk : Phase, f s zk * switchS row N zi zk ∂volume :=
          integral_const_mul K _
      _ ≤ K * (Cs * (1 + ‖velocity zi‖) * signM row N) :=
          mul_le_mul_of_nonneg_left hSbound hK
      _ = K * Cs * (1 + ‖velocity zi‖) * signM row N := by ring
  have hB_bound : ∀ zi : Phase,
      f s zi * |∫ zj : Phase, f s zj * Lpair zi zj ∂volume| ≤
        Cpair * f s zi * Rfac := by
    intro zi
    have hfpos_i : 0 < f s zi := hf.toBaseProfile.positive s hsprof zi
    have hslice := abs_initial_pair_integral_le (α := α) (T := T) (f := f)
      hα hf row hrow (χ := χ) hχ (s := s) hsprof hN (Cψ := Cψ) (Cψ' := Cψ')
      (Mρ := Mρ) (Md := Md) hCψ0 hCψ'0 hscore hψ' hMρ_s hMd_s zi
    have h_eq_int : ∫ zj : Phase, f s zi * f s zj * Lpair zi zj ∂volume
        = f s zi * ∫ zj : Phase, f s zj * Lpair zi zj ∂volume := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun zj => by dsimp [Lpair]; ring
    have hIV' : ∫ y : Pos, |predictionPotential α χ row N y| ∂volume ≤ CV * Rfac := by
      have hIV := hCV hN
      have hle := signRstar_rpow_le (α := α) hrow hd hN
      have hCVnn : 0 ≤ CV := hCV0
      calc ∫ y : Pos, |predictionPotential α χ row N y| ∂volume
          ≤ CV * signRstar row N ^ (4 - α) := hIV
        _ ≤ CV * Rfac := by
            dsimp [Rfac]
            exact mul_le_mul_of_nonneg_left hle hCVnn
    have hslice' : |∫ zj : Phase, f s zi * f s zj * Lpair zi zj ∂volume|
        ≤ 3 * f s zi * (Cψ' * Mρ + 2 * Cψ * Md) * (CV * Rfac) := by
      calc |∫ zj : Phase, f s zi * f s zj * Lpair zi zj ∂volume|
          ≤ 3 * |f s zi| * (Cψ' * Mρ + 2 * Cψ * Md) *
              (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := hslice
        _ = 3 * f s zi * (Cψ' * Mρ + 2 * Cψ * Md) *
              (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := by
            rw [abs_of_pos hfpos_i]
        _ ≤ 3 * f s zi * (Cψ' * Mρ + 2 * Cψ * Md) * (CV * Rfac) := by
            apply mul_le_mul_of_nonneg_left hIV'
            have h1 : 0 ≤ Cψ' * Mρ + 2 * Cψ * Md := by
              have h2 : 0 ≤ Cψ' * Mρ := mul_nonneg hCψ'0 hMρ0
              have h3 : 0 ≤ 2 * Cψ * Md := mul_nonneg (mul_nonneg (by norm_num) hCψ0) hMd0
              linarith
            positivity
    rw [h_eq_int, abs_mul, abs_of_pos hfpos_i] at hslice'
    calc f s zi * |∫ zj : Phase, f s zj * Lpair zi zj ∂volume|
        ≤ 3 * f s zi * (Cψ' * Mρ + 2 * Cψ * Md) * (CV * Rfac) := hslice'
      _ = Cpair * f s zi * Rfac := by dsimp [Cpair]; ring
  have hinner_pt : ∀ zi : Phase,
      |f s zi * ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
        (∫ zj : Phase, f s zj * Lpair zi zj ∂volume))|
        ≤ (K * Cs * Cpair * signM row N * Rfac) *
            (f s zi * (1 + ‖velocity zi‖)) := by
    intro zi
    have hfpos_i : 0 < f s zi := hf.toBaseProfile.positive s hsprof zi
    rw [abs_mul, abs_mul, abs_of_pos hfpos_i]
    have hA := hA_bound zi
    have hB := hB_bound zi
    have hA0 : 0 ≤ |∫ zk : Phase, f s zk * Θ zi zk ∂volume| := abs_nonneg _
    have hB0 : 0 ≤ f s zi * |∫ zj : Phase, f s zj * Lpair zi zj ∂volume| :=
      mul_nonneg hfpos_i.le (abs_nonneg _)
    have hfac0 : 0 ≤ K * Cs * (1 + ‖velocity zi‖) * signM row N := by
      have h1 : 0 ≤ K * Cs := mul_nonneg hK hCs0
      have h2 : 0 ≤ 1 + ‖velocity zi‖ := by positivity
      have h3 : 0 ≤ signM row N := hsignM0
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hmul := mul_le_mul hA hB hB0 hfac0
    calc f s zi * (|∫ zk : Phase, f s zk * Θ zi zk ∂volume| *
          |∫ zj : Phase, f s zj * Lpair zi zj ∂volume|)
        = |∫ zk : Phase, f s zk * Θ zi zk ∂volume| *
            (f s zi * |∫ zj : Phase, f s zj * Lpair zi zj ∂volume|) := by ring
      _ ≤ (K * Cs * (1 + ‖velocity zi‖) * signM row N) *
            (Cpair * f s zi * Rfac) := hmul
      _ = (K * Cs * Cpair * signM row N * Rfac) *
            (f s zi * (1 + ‖velocity zi‖)) := by ring
  have hfm_s : Measurable (fun z : Phase => f s z) :=
    (hf.toBaseProfile.toC2.contDiff_two s hsprof).continuous.measurable
  have hA_strong : StronglyMeasurable
      (fun zi : Phase => ∫ zk : Phase, f s zk * Θ zi zk ∂volume) := by
    have hjoint : StronglyMeasurable
        (Function.uncurry (fun zi zk : Phase => f s zk * Θ zi zk)) := by
      have hmeas : Measurable (fun p : Phase × Phase => f s p.2 * Θ p.1 p.2) :=
        (hfm_s.comp measurable_snd).mul hΘ_meas
      exact hmeas.stronglyMeasurable
    exact StronglyMeasurable.integral_prod_right hjoint
  have hB_strong : StronglyMeasurable
      (fun zi : Phase => ∫ zj : Phase, f s zj * Lpair zi zj ∂volume) := by
    have hjoint : StronglyMeasurable
        (Function.uncurry (fun zi zj : Phase => f s zj * Lpair zi zj)) := by
      have hmeas : Measurable (fun p : Phase × Phase => f s p.2 * Lpair p.1 p.2) :=
        (hfm_s.comp measurable_snd).mul hLpair_meas
      exact hmeas.stronglyMeasurable
    exact StronglyMeasurable.integral_prod_right hjoint
  have hleft_meas : AEStronglyMeasurable (fun zi : Phase =>
      |f s zi * ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
        (∫ zj : Phase, f s zj * Lpair zi zj ∂volume))|) volume := by
    have hprod : Measurable (fun zi : Phase =>
        f s zi * ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
          (∫ zj : Phase, f s zj * Lpair zi zj ∂volume))) :=
      hfm_s.mul (hA_strong.measurable.mul hB_strong.measurable)
    have habs : Measurable (fun zi : Phase =>
        |f s zi * ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
          (∫ zj : Phase, f s zj * Lpair zi zj ∂volume))|) := by
      simpa [Real.norm_eq_abs] using hprod.norm
    exact habs.aestronglyMeasurable
  have hCwin := (hCw s hsprof).1
  have hCwbound := (hCw s hsprof).2
  have hmaj_int : Integrable (fun zi : Phase =>
      (K * Cs * Cpair * signM row N * Rfac) *
        (f s zi * (1 + ‖velocity zi‖))) volume :=
    hCwin.const_mul _
  have hleft_int : Integrable (fun zi : Phase =>
      |f s zi * ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
        (∫ zj : Phase, f s zj * Lpair zi zj ∂volume))|) volume := by
    refine hmaj_int.mono' hleft_meas (Filter.Eventually.of_forall fun zi => ?_)
    simpa [Real.norm_eq_abs] using hinner_pt zi
  have hconst_nonneg : 0 ≤ K * Cs * Cpair * signM row N * Rfac := by
    have h1 : 0 ≤ K * Cs := mul_nonneg hK hCs0
    have h2 : 0 ≤ K * Cs * Cpair := mul_nonneg h1 hCpair0
    have h3 : 0 ≤ K * Cs * Cpair * signM row N := mul_nonneg h2 hsignM0
    exact mul_nonneg h3 hRfac0
  have hint_le : ∫ zi : Phase, |f s zi * ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
        (∫ zj : Phase, f s zj * Lpair zi zj ∂volume))| ∂volume
        ≤ (K * Cs * Cpair * signM row N * Rfac) *
            ∫ zi : Phase, f s zi * (1 + ‖velocity zi‖) ∂volume := by
    have h := integral_mono hleft_int hmaj_int hinner_pt
    calc ∫ zi : Phase, |f s zi * ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
          (∫ zj : Phase, f s zj * Lpair zi zj ∂volume))| ∂volume
        ≤ ∫ zi : Phase, (K * Cs * Cpair * signM row N * Rfac) *
            (f s zi * (1 + ‖velocity zi‖)) ∂volume := h
      _ = (K * Cs * Cpair * signM row N * Rfac) *
            ∫ zi : Phase, f s zi * (1 + ‖velocity zi‖) ∂volume := by
          rw [integral_const_mul]
  calc |∫ zi : Phase, f s zi * ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
        (∫ zj : Phase, f s zj * Lpair zi zj ∂volume)) ∂volume|
      ≤ ∫ zi : Phase, |f s zi * ((∫ zk : Phase, f s zk * Θ zi zk ∂volume) *
        (∫ zj : Phase, f s zj * Lpair zi zj ∂volume))| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ (K * Cs * Cpair * signM row N * Rfac) *
          ∫ zi : Phase, f s zi * (1 + ‖velocity zi‖) ∂volume := hint_le
    _ ≤ (K * Cs * Cpair * signM row N * Rfac) * Cw := by
        apply mul_le_mul_of_nonneg_left hCwbound hconst_nonneg
    _ = C * K * signM row N * Rfac := by dsimp [C]; ring

private lemma signBlock_value_zero_depends {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (row : ScalesRow) {χ : ℝ → ℝ} (n : ℕ) {N : ℕ} (b : SignBlock N)
    {Z Z' : Config N} (h : ∀ t ∈ b.indices, Z t = Z' t) :
    SignBlock.value row χ flow n b s 0 Z = SignBlock.value row χ flow n b s 0 Z' := by
  cases b with
  | pair i j hij =>
      rw [signBlock_value_zero_pair_eq hs row (χ := χ) n i j hij Z,
        signBlock_value_zero_pair_eq hs row (χ := χ) n i j hij Z']
      simp only [SignBlock.indices, Finset.mem_insert, Finset.mem_singleton] at h
      rw [h i (Or.inl rfl), h j (Or.inr rfl)]
  | triple i j k hij hik hjk Θ =>
      rw [signBlock_value_zero_triple_eq hs row (χ := χ) n i j k hij hik hjk Θ Z,
        signBlock_value_zero_triple_eq hs row (χ := χ) n i j k hij hik hjk Θ Z']
      simp only [SignBlock.indices, Finset.mem_insert, Finset.mem_singleton] at h
      rw [h i (Or.inl rfl), h j (Or.inr (Or.inl rfl)), h k (Or.inr (Or.inr rfl))]

theorem lemma_sign_zero_offsets {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (r : ℕ) (hr : r ≤ 64) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
      ∀ (flow : IndependentVlasovFlow α T f)
        (KΘ : ℝ → ℝ) (NΘ : ℝ → ℕ) (η : ℝ), 0 < η →
        ∃ (C : ℝ) (N₁ : ℕ), 0 ≤ C ∧
        ∀ N ≥ N₁, ∀ blocks : Fin r → SignBlock N,
          SignBlocksDisjoint blocks →
          (∀ e, (blocks e).valid) →
          (∀ e, ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
            |SignBlock.multiplier (blocks e) zi zk| ≤
              KΘ η' * (N : ℝ) ^ η' *
                (if (blocks e).isTriple then switchS row N zi zk else 1)) →
          ∀ s ∈ Set.Icc (0 : ℝ) T,
            |∫ Z : Config N,
                signProduct row χ flow n blocks s (fun _ => (0 : ℝ)) Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := by
  obtain ⟨Cp, hCp0, hCp⟩ := lemma_sign_single_pair_zero (α := α) (T := T) (f := f)
    hα hf row hrow hd χ hχ
  obtain ⟨Ct, hCt0, hCt⟩ := initial_triple_integral_le (α := α) (T := T) (f := f)
    hα hf row hrow hd χ hχ
  refine ⟨3, le_rfl, ?_⟩
  intro n hn flow KΘ NΘ η hη
  let η' : ℝ := η / (2 * ((r : ℝ) + 1))
  have hη'pos : 0 < η' := by
    dsimp [η']
    have h1 : (0 : ℝ) < 2 * ((r : ℝ) + 1) := by positivity
    exact div_pos hη h1
  let K : ℝ := |KΘ η'|
  have hK0 : 0 ≤ K := abs_nonneg _
  let Mbig : ℝ := max 1 (max Cp (Ct * K))
  have hMbig1 : 1 ≤ Mbig := le_max_left _ _
  have hMbig0 : 0 ≤ Mbig := le_trans zero_le_one hMbig1
  have hMbigCp : Cp ≤ Mbig := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMbigCtK : Ct * K ≤ Mbig := le_trans (le_max_right _ _) (le_max_right _ _)
  let C : ℝ := Mbig ^ r
  have hC0 : 0 ≤ C := pow_nonneg hMbig0 r
  refine ⟨C, max 1 (NΘ η'), hC0, ?_⟩
  intro N hN blocks hdisj hvalid hmult s hs
  have hNge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge1
  have hNΘ : NΘ η' ≤ N := le_trans (le_max_right _ _) hN
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hf.hT]⟩
  let Rfac : ℝ := signRstar row N ^ (2 + (row.d : ℝ)) / signH row N
  have hRfac0 : 0 ≤ Rfac := by
    dsimp [Rfac]
    exact div_nonneg (Real.rpow_nonneg (signRstar_pos row hNge1).le _) (signH_pos row hNge1).le
  have hsmN : 0 < signm row N := lengthScale_pos (row.m : ℝ) hNge1
  have hsignM0 : 0 ≤ signM row N := by
    unfold signM
    exact mul_nonneg hsmN.le (sq_nonneg _)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hNη'pos : (0 : ℝ) < (N : ℝ) ^ η' := Real.rpow_pos_of_pos hNpos _
  have hmult' : ∀ e : Fin r, ∀ zi zk : Phase,
      |SignBlock.multiplier (blocks e) zi zk| ≤
        (K * (N : ℝ) ^ η') *
          (if (blocks e).isTriple then switchS row N zi zk else 1) := by
    intro e zi zk
    have h := hmult e η' hη'pos hNΘ zi zk
    have hSnn : 0 ≤ (if (blocks e).isTriple then switchS row N zi zk else 1) := by
      by_cases htr : (blocks e).isTriple
      · simp [htr]
        unfold switchS
        split_ifs <;> norm_num
      · simp [htr]
    have hKle : KΘ η' ≤ K := le_abs_self _
    calc |SignBlock.multiplier (blocks e) zi zk|
        ≤ KΘ η' * (N : ℝ) ^ η' *
            (if (blocks e).isTriple then switchS row N zi zk else 1) := h
      _ = KΘ η' * ((N : ℝ) ^ η' *
            (if (blocks e).isTriple then switchS row N zi zk else 1)) := by ring
      _ ≤ K * ((N : ℝ) ^ η' *
            (if (blocks e).isTriple then switchS row N zi zk else 1)) := by
          apply mul_le_mul_of_nonneg_right hKle
          exact mul_nonneg hNη'pos.le hSnn
      _ = (K * (N : ℝ) ^ η') *
            (if (blocks e).isTriple then switchS row N zi zk else 1) := by ring
  have hds_le : signTripleCount blocks ≤ r := by
    unfold signTripleCount
    calc ∑ e : Fin r, (if (blocks e).isTriple then (1 : ℕ) else 0)
        ≤ ∑ _e : Fin r, 1 := by
          apply Finset.sum_le_sum
          intro e _
          split_ifs <;> norm_num
      _ = r := by simp
  -- factorization under the product law
  haveI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_strongProfile hα hf hsprof
  have hfac := integral_prod_eq_prod_of_disjoint
    (ι := Fin N) (μ := oneParticleMeasure (f s))
    (S := fun e : Fin r => (blocks e).indices) hdisj
    (F := fun e : Fin r => fun Z : Config N =>
      SignBlock.value row χ flow n (blocks e) s 0 Z)
    (fun e Z Z' h => signBlock_value_zero_depends (α := α) (T := T) (f := f)
      (flow := flow) hsprof row (χ := χ) n (blocks e) h)
  have hprod_eq : ∫ Z : Config N, signProduct row χ flow n blocks s (fun _ => (0 : ℝ)) Z
        ∂(productLaw f s N)
      = ∏ e : Fin r, ∫ Z : Config N,
          SignBlock.value row χ flow n (blocks e) s 0 Z ∂(productLaw f s N) := by
    have h := hfac
    simpa [signProduct, productLaw, productMeasure] using h
  let B : Fin r → ℝ := fun e =>
    if (blocks e).isTriple then Ct * (K * (N : ℝ) ^ η') * signM row N * Rfac
    else Cp * Rfac
  have hB0 : ∀ e, 0 ≤ B e := by
    intro e
    dsimp [B]
    split_ifs
    · have h1 : 0 ≤ Ct := hCt0
      have h2 : 0 ≤ K * (N : ℝ) ^ η' := mul_nonneg hK0 hNη'pos.le
      have h3 : 0 ≤ signM row N := hsignM0
      positivity
    · exact mul_nonneg hCp0 hRfac0
  have hfactor_bound : ∀ e : Fin r,
      |∫ Z : Config N, SignBlock.value row χ flow n (blocks e) s 0 Z
          ∂(productLaw f s N)| ≤ B e := by
    intro e
    cases hb : blocks e with
    | pair i j hij =>
        have heq : ∫ Z : Config N,
              SignBlock.value row χ flow n (SignBlock.pair i j hij) s 0 Z
              ∂(productLaw f s N)
            = ∫ Z : Config N,
                signProduct row χ flow n (fun _ : Fin 1 => SignBlock.pair i j hij)
                  s (fun _ => (0 : ℝ)) Z ∂(productLaw f s N) := by
          simp [signProduct]
        have hbound := hCp N hNge1 flow n s hs i j hij
        have hB_eq : B e = Cp * Rfac := by
          dsimp [B]
          simp [hb, SignBlock.isTriple]
        rw [heq, hB_eq]
        exact hbound
    | triple i j k hij hik hjk Θ =>
        have hvalid_meas : Measurable (Function.uncurry Θ) := by
          have hv := hvalid e
          simpa [hb, SignBlock.valid] using hv
        have hΘle : ∀ zi zk : Phase, |Θ zi zk| ≤ (K * (N : ℝ) ^ η') * switchS row N zi zk := by
          intro zi zk
          have h := hmult' e zi zk
          simpa [hb, SignBlock.isTriple, SignBlock.multiplier] using h
        have heq : ∫ Z : Config N,
              SignBlock.value row χ flow n (SignBlock.triple i j k hij hik hjk Θ) s 0 Z
              ∂(productLaw f s N)
            = ∫ Z : Config N,
                Θ (Z i) (Z k) * initialPairL α χ row N f s (Z i) (Z j)
                  ∂(productLaw f s N) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun Z =>
            signBlock_value_zero_triple_eq hsprof row (χ := χ) n i j k hij hik hjk Θ Z
        have hbound := hCt N hNge1 s hs
          (K * (N : ℝ) ^ η') (mul_nonneg hK0 hNη'pos.le)
          i j k hij hik hjk Θ hvalid_meas hΘle
        have hB_eq : B e = Ct * (K * (N : ℝ) ^ η') * signM row N * Rfac := by
          dsimp [B]
          simp [hb, SignBlock.isTriple]
        rw [heq, hB_eq]
        exact hbound
  have hstep1 : |∫ Z : Config N, signProduct row χ flow n blocks s (fun _ => (0 : ℝ)) Z
        ∂(productLaw f s N)|
      ≤ ∏ e : Fin r, B e := by
    rw [hprod_eq]
    calc |∏ e : Fin r, ∫ Z : Config N, SignBlock.value row χ flow n (blocks e) s 0 Z
            ∂(productLaw f s N)|
        = ∏ e : Fin r, |∫ Z : Config N, SignBlock.value row χ flow n (blocks e) s 0 Z
            ∂(productLaw f s N)| := by
          simpa using Finset.abs_prod (Finset.univ : Finset (Fin r))
            (fun e => ∫ Z : Config N, SignBlock.value row χ flow n (blocks e) s 0 Z
              ∂(productLaw f s N))
      _ ≤ ∏ e : Fin r, B e := by
          apply Finset.prod_le_prod₀
          · intro e _
            exact abs_nonneg _
          · intro e _
            exact hfactor_bound e
  -- evaluate the product of the block bounds
  have hB_prod_eq : ∏ e : Fin r, B e =
      (∏ e : Fin r, if (blocks e).isTriple then
          Ct * (K * (N : ℝ) ^ η') * signM row N else Cp) * Rfac ^ r := by
    have h1 : ∀ e : Fin r, B e =
        (if (blocks e).isTriple then Ct * (K * (N : ℝ) ^ η') * signM row N else Cp) * Rfac := by
      intro e
      dsimp [B]
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.prod_mul_distrib]
    simp
  have hA_prod_le : ∏ e : Fin r, (if (blocks e).isTriple then
        Ct * (K * (N : ℝ) ^ η') * signM row N else Cp)
      ≤ Mbig ^ r * ((N : ℝ) ^ η') ^ signTripleCount blocks *
          signM row N ^ signTripleCount blocks := by
    have hterm : ∀ e : Fin r,
        (if (blocks e).isTriple then Ct * (K * (N : ℝ) ^ η') * signM row N else Cp)
          ≤ Mbig * (if (blocks e).isTriple then (N : ℝ) ^ η' * signM row N else 1) := by
      intro e
      split_ifs with htr
      · have h1 : Ct * (K * (N : ℝ) ^ η') * signM row N
            = (Ct * K) * ((N : ℝ) ^ η' * signM row N) := by ring
        rw [h1]
        have hm := mul_le_mul_of_nonneg_right hMbigCtK
          (mul_nonneg hNη'pos.le hsignM0)
        linarith
      · simpa [mul_one] using hMbigCp
    calc ∏ e : Fin r, (if (blocks e).isTriple then Ct * (K * (N : ℝ) ^ η') *
            signM row N else Cp)
        ≤ ∏ e : Fin r, (Mbig * (if (blocks e).isTriple then
            (N : ℝ) ^ η' * signM row N else 1)) := by
          apply Finset.prod_le_prod₀
          · intro e _
            split_ifs with htr
            · exact mul_nonneg (mul_nonneg hCt0 (mul_nonneg hK0 hNη'pos.le)) hsignM0
            · exact hCp0
          · intro e _
            exact hterm e
      _ = Mbig ^ r * ∏ e : Fin r, (if (blocks e).isTriple then
            (N : ℝ) ^ η' * signM row N else 1) := by
          rw [Finset.prod_mul_distrib]
          simp
      _ = Mbig ^ r * ((N : ℝ) ^ η' * signM row N) ^ signTripleCount blocks := by
          congr 1
          have hp : ∀ e : Fin r,
              (if (blocks e).isTriple then (N : ℝ) ^ η' * signM row N else (1 : ℝ))
                = ((N : ℝ) ^ η' * signM row N) ^ (if (blocks e).isTriple then 1 else 0) := by
            intro e
            split_ifs <;> simp
          simp_rw [hp]
          rw [Finset.prod_pow_eq_pow_sum]
          rfl
      _ = Mbig ^ r * ((N : ℝ) ^ η') ^ signTripleCount blocks *
            signM row N ^ signTripleCount blocks := by
          rw [mul_pow]
          ring
  have hNfac_le : ((N : ℝ) ^ η') ^ signTripleCount blocks ≤ (N : ℝ) ^ η := by
    have hη'rd : η' * (signTripleCount blocks : ℝ) ≤ η := by
      have hrs_le : (signTripleCount blocks : ℝ) ≤ (r : ℝ) + 1 := by
        have hnat : signTripleCount blocks ≤ r + 1 := le_trans hds_le (Nat.le_succ r)
        exact_mod_cast hnat
      dsimp [η']
      have hdenpos : 0 < 2 * ((r : ℝ) + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenpos]
      have hs2 : (signTripleCount blocks : ℝ) ≤ 2 * ((r : ℝ) + 1) := by
        nlinarith [hrs_le]
      exact mul_le_mul_of_nonneg_left hs2 hη.le
    calc ((N : ℝ) ^ η') ^ signTripleCount blocks
        = (N : ℝ) ^ (η' * (signTripleCount blocks : ℝ)) := by
          rw [Real.rpow_mul hNpos.le]
          norm_num
      _ ≤ (N : ℝ) ^ η := Real.rpow_le_rpow_of_exponent_le hN1 hη'rd
  have hprod_bound : ∏ e : Fin r, B e ≤
      C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks * Rfac ^ r := by
    rw [hB_prod_eq]
    have hsgnpow0 : 0 ≤ signM row N ^ signTripleCount blocks := pow_nonneg hsignM0 _
    have hNpow0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le _
    have hRpow0 : 0 ≤ Rfac ^ r := pow_nonneg hRfac0 r
    have hMb0 : 0 ≤ Mbig ^ r := pow_nonneg hMbig0 r
    have h1 : (∏ e : Fin r, (if (blocks e).isTriple then
          Ct * (K * (N : ℝ) ^ η') * signM row N else Cp)) * Rfac ^ r
        ≤ (Mbig ^ r * ((N : ℝ) ^ η') ^ signTripleCount blocks *
            signM row N ^ signTripleCount blocks) * Rfac ^ r :=
      mul_le_mul_of_nonneg_right hA_prod_le hRpow0
    have h2 : Mbig ^ r * ((N : ℝ) ^ η') ^ signTripleCount blocks *
          signM row N ^ signTripleCount blocks
        ≤ Mbig ^ r * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks := by
      have hnn : 0 ≤ Mbig ^ r := pow_nonneg hMbig0 r
      have hsn : 0 ≤ signM row N ^ signTripleCount blocks := hsgnpow0
      have htmp := mul_le_mul_of_nonneg_left hNfac_le
        (mul_nonneg hnn hsn)
      calc Mbig ^ r * ((N : ℝ) ^ η') ^ signTripleCount blocks *
            signM row N ^ signTripleCount blocks
          = Mbig ^ r * (((N : ℝ) ^ η') ^ signTripleCount blocks *
              signM row N ^ signTripleCount blocks) := by ring
        _ ≤ Mbig ^ r * ((N : ℝ) ^ η * signM row N ^ signTripleCount blocks) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hNfac_le hsn) hnn
        _ = Mbig ^ r * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks := by ring
    calc (∏ e : Fin r, (if (blocks e).isTriple then
            Ct * (K * (N : ℝ) ^ η') * signM row N else Cp)) * Rfac ^ r
        ≤ (Mbig ^ r * ((N : ℝ) ^ η') ^ signTripleCount blocks *
            signM row N ^ signTripleCount blocks) * Rfac ^ r := h1
      _ ≤ (Mbig ^ r * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks) *
            Rfac ^ r := by
          apply mul_le_mul_of_nonneg_right _ hRpow0
          exact h2
      _ = C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks * Rfac ^ r := by
          dsimp [C]
  calc |∫ Z : Config N, signProduct row χ flow n blocks s (fun _ => (0 : ℝ)) Z
        ∂(productLaw f s N)|
      ≤ ∏ e : Fin r, B e := hstep1
    _ ≤ C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks * Rfac ^ r := hprod_bound

end RieszChaos
