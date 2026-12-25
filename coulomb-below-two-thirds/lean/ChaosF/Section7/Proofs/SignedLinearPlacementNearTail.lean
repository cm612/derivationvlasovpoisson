module
public import ChaosF.Section7.Proofs.SignedNearColourFromGeometry
public import ChaosF.Section7.Proofs.SignedPrescribedNearGeometry
public import ChaosF.Section7.Proofs.SignedNearGroupedObjectives
public import ChaosF.Section7.Proofs.SignedNearCostsMeas
public import ChaosF.Section7.Proofs.SignedColourFibreSum
public import ChaosF.Section7.Proofs.SignedKernelImpulseMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

/-- The actual linear near-impulse tail for a prescribed set of retained
placements. The input tests are uncoloured total weight and tube
incidence. These alone control the projected near term of the full
outside-source row after colouring. -/
theorem signed_linear_placement_near_tail_uniform (T pad Cf cf : ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ {F : Pred} {N m : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) 
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (Q : Set Phase) (hQ : MeasurableSet Q)
    (R : ℝ) (hQr : ∀ z∈Q, ‖z.2‖ ≤ R)
    (k₀ : ℕ) (hk₀ : b/rr L ≤ (2:ℝ)^k₀)
    (v : ℕ → ℕ) (hv : ∀ k∈Finset.range (k₀+1),
      2*(R+Cf*L.I.h) ≤ (2:ℝ)^(v k)*(b/(2:ℝ)^k/L.I.h))
    (hsmall : Cf*L.I.h^2 ≤ 1/24)
    (w : (Fin (m+1) → Fin N) → (Fin (m+1) → Phase) → ℝ)
    (hw : ∀ t, Measurable (w t)) (hw₀ : ∀ t z, 0 ≤ w t z)
    (hR : 0 ≤ R),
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
      let X := fun z => Q.indicator (signedKernelImpulse F L U₀ z)
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*q*l*b+B*p)))*t/3
      let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
      let wZ := fun (Z : Config N) t => w t (Z ∘ t)
      let π := fun (Z : Config N) i => ∑ t∈I, if t 0=i then wZ Z t else 0
      ∀ (G : Set (Config N)), MeasurableSet G →
        (∀ Z∈G, (∀ i, ‖(Z i).2‖ ≤ R) ∧ (∑ i, π Z i)≤W ∧
          (∀ k∈Finset.range (k₀+1), ∀ u∈U k, ∀ z∈Q,
            ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
              ‖(F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a z).1‖ ≤ 3*r k ∧
              ‖(F.E.φ t L.I.a (Z i)).2-(F.E.φ t L.I.a z).2‖ ≤ 3*u), π Z i ≤
            W*(l*(r k)^2*u*min 1 (u^3))+B)) →
      let Y := fun (Z : Config N) => ∑ t∈I, wZ Z t*
        ‖∑ j∈Finset.univ \ Finset.univ.image t,
          (rproj p (X (Z (t 0)) (Z j))-∫ u, rproj p (X (Z (t 0)) u) ∂μ)‖
      ∀ δ : ℝ≥0∞, δ≠0 → δ≠∞ →
        (Measure.pi fun _ : Fin N => μ)
          (G ∩ {Z | (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(Real.sqrt 2*σ)+E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p))*δ) < ENNReal.ofReal (Y Z)}) ≤
          ENNReal.ofReal (Real.exp (-t))/δ := by
  obtain ⟨C,u₀,hC,hu₀,hUniform⟩ := signed_near_colour_tails_from_geometry_uniform T pad Cf cf
  refine ⟨C,u₀,hC,hu₀,?_⟩
  classical
  intro F N m L χ hχ P Bs h Λ hL b hb he hd μ hProb K hK hμ Q hQ R hQr k₀ hk₀ v hv hsmall w hw hw₀ hR
  let ρ := signedColourLaw (Fin N)
  haveI : IsProbabilityMeasure ρ := by unfold ρ signedColourLaw; infer_instance
  let col := fun (c : Fin N → Bool) (i : Fin N) => c i=true
  have hTail := hUniform L χ hχ P Bs h hL b hb he hd μ K hK hμ Q hQ R hQr k₀ hk₀ v hv hsmall ρ col
  intro ha hWin hr₁ hrh hh₀ hh₁ W B p V t hW hB hp hV ht
  dsimp only
  intro hRate G hG hg
  intro δ hδ hδtop
  let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let wZ := fun (Z : Config N) t => w t (Z ∘ t)
  let π := fun (Z : Config N) i => ∑ t∈I, if t 0=i then wZ Z t else 0
  let πc := fun (Z : Config N) c i => signedColourPlacement c w Z i
  let πv := fun c z => πc (signedColourMarks c z) c
  let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
  let X := fun z => Q.indicator (signedKernelImpulse F L U₀ z)
  let M := fun z => ∫ u, rproj p (X z u) ∂μ
  let f := fun (Z : Config N) i j => rproj p (X (Z i) (Z j))-M (Z i)
  let A₁ := fun (Z : Config N) (c : Fin N → Bool) => ENNReal.ofReal
    (∑ i, πc Z c i*‖∑ j, if c j=false then f Z i j else 0‖)
  let Y := fun (Z : Config N) => ENNReal.ofReal (∑ t∈I, wZ Z t*
    ‖∑ j∈Finset.univ \ Finset.univ.image t, f Z (t 0) j‖)
  have hU₀ : Measurable U₀ := (xt_out_meas hχ h.env.cut he (rr L)).sub (xt_out_meas hχ h.env.cut he b)
  have hWin' : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad :=
    fun u hu => hWin ⟨hu.1,by linarith [hu.2,hL.len]⟩
  have hX : Measurable (Function.uncurry X) := by
    have hK := signed_kernel_impulse_meas (F:=F) L h.env.flow ha hWin' hL.order U₀ hU₀
    have hm := hK.indicator (measurable_snd hQ)
    convert hm using 1
    funext x
    by_cases hx : x.2∈Q <;> simp [X,Function.uncurry,hx]
  have hM := signed_near_clipped_mean_measurable X hX μ p
  have hA₁ : Measurable (Function.uncurry A₁) :=
    (signed_near_costs_measurable (fun (Z : Config N) i j => X (Z i) (Z j))
      (fun Z i => M (Z i)) πc p
      (fun i j => show Measurable (Function.uncurry X ∘ fun Z : Config N => (Z i,Z j)) from
        hX.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
      (fun i => hM.comp (measurable_pi_apply i)) (fun c i => signed_prescribed_colour_measurable c w hw i)).1
  have hMe (z) : ‖M z‖ ≤ p := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hs : Measurable (fun u => rproj p (X z u)) := by
      have hr : Measurable (rproj p) := by
        unfold rproj
        exact (measurable_const.min (measurable_const.div continuous_norm.measurable)).smul measurable_id
      exact hr.comp (hX.comp (measurable_const.prodMk measurable_id))
    have hpoint (u) : ‖rproj p (X z u)‖ ≤ p :=
      (signed_rproj_norm p hp.le _).trans_le (min_le_left _ _)
    have hi : Integrable (fun u => rproj p (X z u)) μ :=
      Integrable.of_bound hs.aestronglyMeasurable p (ae_of_all _ hpoint)
    exact (integral_mono hi.norm (integrable_const p) hpoint).trans_eq (by simp)
  have hπ₀ Z c i : 0≤πc Z c i := by
    apply Finset.sum_nonneg
    intro t _
    split_ifs <;> simp [hw₀]
  have hπle Z c i : πc Z c i≤π Z i := signed_colour_placement_le c w Z (fun t => hw₀ t _) i
  have hcap Z (hZG : Z∈G) c : A₁ Z c≤ENNReal.ofReal (W*(2*(N:ℝ)*p)) := by
    apply ENNReal.ofReal_le_ofReal
    have hsum (i) : ‖∑ j, if c j=false then f Z i j else 0‖≤2*(N:ℝ)*p := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin N, (2*p) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs
          · exact (norm_sub_le _ _).trans ((add_le_add ((signed_rproj_norm p hp.le _).trans_le
              (min_le_left _ _)) (hMe _)).trans_eq (by ring))
          · simpa using (show 0≤2*p by positivity)
        _ = _ := by simp [nsmul_eq_mul]; ring
    calc
      _ ≤ ∑ i, πc Z c i*(2*(N:ℝ)*p) := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (hsum i) (hπ₀ Z c i))
      _ = (∑ i, πc Z c i)*(2*(N:ℝ)*p) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum fun i _ => hπle Z c i).trans (hg Z hZG).2.1) (by positivity)
  have hAvg Z (_ : Z∈G) : Y Z ≤ (2:ℝ≥0∞)^(m+2)*(∫⁻ c, A₁ Z c ∂ρ) := by
    simpa only [Y,A₁,πc,signedColourPlacement,wZ,I,ρ,Function.comp_apply] using
      (signed_near_grouped_objectives (wZ Z) (fun t => hw₀ t _) (f Z) (fun _ _ => 0)
        (fun _ _ => le_rfl) p hp.le).1
  have hFib (c : Fin N → Bool) (a : {i // col c i} → Phase) (j : {i // ¬col c i} → Phase) :
      ∀ i, c i=true → signedColourMarks c a i =
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (col c)).symm (a,j) i := by
    intro i hi
    simp [signedColourMarks,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd_symm_apply,col,hi]
  let r := fun k : ℕ => b/(2:ℝ)^k
  let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let J := (Finset.range (k₀+1)).sigma U
  let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
  let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
  let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*charge N*l*b+B*p)))*t/3
  let T₂ := fun (Z : Config N) (c : Fin N → Bool) => ENNReal.ofReal
    (∑ i, πc Z c i*signedHuber p ‖∑ j, if c j=false then f Z i j else 0‖)
  let T₃ := fun (Z : Config N) (c : Fin N → Bool) => ENNReal.ofReal
    (∑ i, πc Z c i*(∑ j, if c j=false then (if p < ‖X (Z i) (Z j)‖ then p else 0) else 0))
  refine hTail ha hWin hr₁ hrh hh₀ hh₁ signedColourMarks πv W B p V t hW hB hp hV ht hRate
    G hG ?_ A₁ T₂ T₃ ?_ A₁ (W*(Real.sqrt 2*σ)+E) (Or.inl ⟨rfl,le_rfl⟩)
    hA₁ Y _ _ δ hδ hδtop hcap hAvg
  · intro c a
    dsimp only
    rintro ⟨j,hj⟩
    let Z := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (col c)).symm (a,j)
    have hEq (i) : πv c a i = πc Z c i := signed_colour_placement_congr c w _ _ (hFib c a j) i
    have hz (i) (hi : ¬c i=true) : πv c a i=0 := by
      apply Finset.sum_eq_zero
      intro t _
      split_ifs with hh
      · exact False.elim (hi (hh.1 ▸ hh.2 _ (Finset.mem_image_of_mem t (Finset.mem_univ 0))))
      · rfl
    obtain ⟨hvel,hWt,hTube⟩ := hg Z hj
    refine ⟨?_,fun i => (hEq i).symm ▸ hπ₀ Z c i,
      (Finset.sum_le_sum (fun i _ => (hEq i).le.trans (hπle Z c i))).trans hWt,?_⟩
    · intro i
      by_cases hi : c i=true
      · rw [hFib c a j i hi]; exact hvel i
      · simpa [signedColourMarks,hi] using hR
    · intro k hk u hu z hzQ
      refine (signed_cut_colour_tube_le (F:=F) L Z (signedColourMarks c a) (col c) (hFib c a j)
        ∅ (π Z) (πv c a) (by intro i; apply Finset.sum_nonneg; intro t _; split_ifs <;> simp [wZ,hw₀])
        (fun i => (hEq i).le.trans (hπle Z c i)) (fun i hi => hz i (by simpa [col] using hi))
        z (3*r k) (3*u)).trans ?_
      simpa only [Finset.sdiff_empty,norm_sub_rev (a := (F.E.φ _ L.I.a z).1),
        norm_sub_rev (a := (F.E.φ _ L.I.a z).2)] using hTube k hk u hu z hzQ
  · intro c a j
    dsimp only
    intro _
    let Z := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (col c)).symm (a,j)
    have hEq (i) : πv c a i = πc Z c i := signed_colour_placement_congr c w _ _ (hFib c a j) i
    have hrow (i) : (∑ j', if c j'=false then f Z i j' else 0) =
        ∑ j', (rproj p (X (Z i) (j j'))-M (Z i)) :=
      signed_colour_fibre_sum c a j (fun u => rproj p (X (Z i) u)-M (Z i))
    have hfl (i) : (∑ j', if c j'=false then (if p < ‖X (Z i) (Z j')‖ then p else 0) else 0) =
        ∑ j', if p < ‖X (Z i) (j j')‖ then p else 0 :=
      signed_colour_fibre_sum c a j (fun u => if p < ‖X (Z i) u‖ then p else 0)
    have hi₀ (i) (hi : ¬c i=true) : πc Z c i=0 := by
      apply Finset.sum_eq_zero
      intro t _
      split_ifs with hh
      · exact False.elim (hi (hh.1 ▸ hh.2 _ (Finset.mem_image_of_mem t (Finset.mem_univ 0))))
      · rfl
    have hrow' (i) : πc Z c i*‖∑ j', if c j'=false then f Z i j' else 0‖ =
        πv c a i*‖∑ j', (rproj p (X (signedColourMarks c a i) (j j'))-M (signedColourMarks c a i))‖ := by
      rw [hEq,hrow]
      by_cases hi : c i=true
      · rw [hFib c a j i hi]
      · simp [hi₀ i hi]
    refine ⟨congrArg ENNReal.ofReal (Finset.sum_congr rfl (fun i _ => hrow' i)),?_,?_⟩
    · apply congrArg ENNReal.ofReal
      apply Finset.sum_congr rfl
      intro i _
      change πc Z c i*signedHuber p ‖∑ j', if c j'=false then f Z i j' else 0‖ =
        πv c a i*signedHuber p ‖∑ j', (rproj p (X (signedColourMarks c a i) (j j'))-
          M (signedColourMarks c a i))‖
      rw [hEq,hrow]
      by_cases hi : c i=true
      · rw [hFib c a j i hi]
      · rw [hi₀ i hi,zero_mul,zero_mul]
    · apply congrArg ENNReal.ofReal
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [hEq,hfl,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j' _
      change πc Z c i*(if p < ‖X (Z i) (j j')‖ then p else 0) =
        πc Z c i*(if p < ‖X (signedColourMarks c a i) (j j')‖ then p else 0)
      by_cases hi : c i=true
      · exact congrArg (fun y : Phase => πc Z c i*(if p < ‖X y (j j')‖ then p else 0))
          (hFib c a j i hi).symm
      · rw [hi₀ i hi,zero_mul,zero_mul]

/-- Specialization of the uniform estimate to the given restart. -/
theorem signed_linear_placement_near_tail {F : Pred} {N m : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (Q : Set Phase) (hQ : MeasurableSet Q)
    (R : ℝ) (hQr : ∀ z∈Q, ‖z.2‖ ≤ R)
    (k₀ : ℕ) (hk₀ : b/rr L ≤ (2:ℝ)^k₀)
    (v : ℕ → ℕ) (hv : ∀ k∈Finset.range (k₀+1),
      2*(R+Cf*L.I.h) ≤ (2:ℝ)^(v k)*(b/(2:ℝ)^k/L.I.h))
    (hsmall : Cf*L.I.h^2 ≤ 1/24)
    (w : (Fin (m+1) → Fin N) → (Fin (m+1) → Phase) → ℝ)
    (hw : ∀ t, Measurable (w t)) (hw₀ : ∀ t z, 0 ≤ w t z)
    (hR : 0 ≤ R) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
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
      let X := fun z => Q.indicator (signedKernelImpulse F L U₀ z)
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*q*l*b+B*p)))*t/3
      let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
      let wZ := fun (Z : Config N) t => w t (Z ∘ t)
      let π := fun (Z : Config N) i => ∑ t∈I, if t 0=i then wZ Z t else 0
      ∀ (G : Set (Config N)), MeasurableSet G →
        (∀ Z∈G, (∀ i, ‖(Z i).2‖ ≤ R) ∧ (∑ i, π Z i)≤W ∧
          (∀ k∈Finset.range (k₀+1), ∀ u∈U k, ∀ z∈Q,
            ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
              ‖(F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a z).1‖ ≤ 3*r k ∧
              ‖(F.E.φ t L.I.a (Z i)).2-(F.E.φ t L.I.a z).2‖ ≤ 3*u), π Z i ≤
            W*(l*(r k)^2*u*min 1 (u^3))+B)) →
      let Y := fun (Z : Config N) => ∑ t∈I, wZ Z t*
        ‖∑ j∈Finset.univ \ Finset.univ.image t,
          (rproj p (X (Z (t 0)) (Z j))-∫ u, rproj p (X (Z (t 0)) u) ∂μ)‖
      ∀ δ : ℝ≥0∞, δ≠0 → δ≠∞ →
        (Measure.pi fun _ : Fin N => μ)
          (G ∩ {Z | (2:ℝ≥0∞)^(m+2)*(ENNReal.ofReal (W*(Real.sqrt 2*σ)+E)+
            ENNReal.ofReal (W*(2*(N:ℝ)*p))*δ) < ENNReal.ofReal (Y Z)}) ≤
          ENNReal.ofReal (Real.exp (-t))/δ := by
  obtain ⟨C,u₀,hC,hu₀,hUniform⟩ := signed_linear_placement_near_tail_uniform T pad Cf cf
  exact ⟨C,u₀,hC,hu₀,hUniform L χ hχ P Bs h hL b hb he hd μ K hK hμ Q hQ R hQr k₀ hk₀ v hv hsmall w hw hw₀ hR⟩

end ChaosF.S7
