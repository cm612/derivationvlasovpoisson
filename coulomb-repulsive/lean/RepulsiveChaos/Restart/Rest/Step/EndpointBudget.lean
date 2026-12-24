module
public import RepulsiveChaos.Restart.Rest.Step.CoefficientError
public import RepulsiveChaos.Restart.Rest.Step.ScaledReference
public import RepulsiveChaos.Restart.Rest.Step.PairRemainder
public import RepulsiveChaos.Restart.Rest.Step.PairSums

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

theorem stepUnscale_forward_error {N : ℕ} (s : PhysicalStep N) (hN : 1≤N) (i : Fin N) :
    refStep s false s.b i+stepUnscale N (scaledError s false s.b i)=physical s s.b i := by
  have hD : 0<spacingD N := spacingD_pos (by omega)
  apply Prod.ext
  · change (refStep s false s.b i).1+spacingD N • ((spacingD N)⁻¹ • ((physical s s.b i).1-(refStep s false s.b i).1))=_
    rw [smul_smul,mul_inv_cancel₀ hD.ne',one_smul]
    abel
  · change (refStep s false s.b i).2+((physical s s.b i).2-(refStep s false s.b i).2)=_
    abel

/-- A fixed shell's analytical bounds, abstracted from shell_taylor. -/
structure EndpointAnalytic (B U ell : ℝ) (P I : Phase → Phase → ℝ)
    (M : Phase → Phase → ℝ → ℝ) : Prop where
  P_symm : ∀ z z',P z z'=P z' z
  I_symm : ∀ z z',I z z'=I z' z
  M_symm : ∀ z z' w,M z z' w=M z' z w
  I_pos : ∀ z z',0≤I z z'
  P_bound : ∀ z z', |P z z'|≤B*U*I z z'
  M_nonneg : ∀ z z' w,0≤w→0≤M z z' w
  M_upper : ∀ z z' w,0≤w→M z z' w≤B*U*w*I z z'
  M_lower : ∀ z z' w,0≤w→U*I z z'*w*min w 1≤M z z' w
  M_mono : ∀ z z',MonotoneOn (M z z') (Ici 0)

set_option maxHeartbeats 700000 in
/-- The finite-list endpoint estimate from the two-array pair lemma.
All remainder terms are evaluated on their own reference array. -/
theorem shell_endpoint_budget {N : ℕ} (T pad Cdata cdata : ℝ)
    (s : PhysicalStep N) (hs : s.Valid T pad Cdata cdata) (S : Finset (Fin N))
    (B small Λ C₁ B' Bclip U ell : ℝ)
    (hLaw : PairRemainderLaw B small Λ C₁ B') (hB' : 0≤B') (hell : 0<ell)
    (hU : 0≤U) (hBclip : 0≤Bclip)
    (P I : Phase → Phase → ℝ) (M : Phase → Phase → ℝ → ℝ)
    (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (hA : EndpointAnalytic B U ell P I M) :
    let Y := refStep s false s.b
    let X := physical s s.b
    let c := coefficient s.δ s.σ false ell (Bclip*(spacingD N)^2) s.f s.φ s.a s.b Y Finset.univ
    let cb := coefficient s.δ s.σ true ell (Bclip*(spacingD N)^2) s.f s.φ s.a s.b X Finset.univ
    (∀ i, ‖scaledError s false s.b i‖≤Λ*‖scaledError s true s.a i‖) →
    (∀ i∈S,∀ j∈S,j≠i→
      ‖g (Y i) (Y j)‖≤B*(U/ell)*I (Y i) (Y j) ∧
        ∀ e e' : Phase, (‖e‖+‖e'‖)/ell≤small →
          |P (Y i+stepUnscale N e) (Y j+stepUnscale N e')-P (Y i) (Y j)-
            g (Y i) (Y j) e-g (Y j) (Y i) e'|≤B*M (Y i) (Y j) ((‖e‖+‖e'‖)/ell)) →
    ∀ L V Vb Rcap : ℝ, 0≤Rcap →
    |offdiagSum S (fun i j=>g (Y i) (Y j) (c i).1)|≤L →
    offdiagSum S (fun i j=>M (Y i) (Y j) (C₁*‖c i‖/ell))≤V →
    offdiagSum S (fun i j=>M (X i) (X j) (C₁*‖cb i‖/ell))≤Vb →
    (∀ i∈S,(∑ j∈S.filter (fun j=>j≠i),U*I (Y i) (Y j)/ell)≤Rcap) →
    (∀ i∈S,(∑ j∈S.filter (fun j=>j≠i),U*I (X i) (X j)/ell)≤Rcap) →
    |pairSum S P X-pairSum S P Y|≤
      L+B'*(V+Vb+Rcap*(∑ i∈S,stepRemainder s false i)+Rcap*(∑ i∈S,stepRemainder s true i)) := by
  intro Y X c cb hcompare hTaylor L V Vb Rcap hRcap hlin hcost hcostb hR hRb
  obtain ⟨hN,hδ,hδ',hσ,hσ',ht,hf,hφ,hinit,ha,hb,hlen⟩ := hs
  let e := fun i=>scaledError s false s.b i
  let eb := fun i=>scaledError s true s.a i
  let r := fun i=>stepRemainder s false i
  let rb := fun i=>stepRemainder s true i
  let Mtot := fun i j=>M (Y i) (Y j) (C₁*‖c i‖/ell)+M (X i) (X j) (C₁*‖cb i‖/ell)
  let Rtot := fun i j=>U*I (Y i) (Y j)/ell*r i+U*I (X i) (X j)/ell*rb i
  let G := fun i j=>g (Y i) (Y j) (c i).1
  have hc (i : Fin N) : (c i).2=0→‖e i-(c i).1‖≤r i :=
    (coefficient_vs_error T pad Cdata cdata s hf hφ ha hb false ell (Bclip*(spacingD N)^2) hell (by positivity) i).1
  have hcf (i : Fin N) : (c i).2≠0→ell≤‖c i‖ :=
    (coefficient_vs_error T pad Cdata cdata s hf hφ ha hb false ell (Bclip*(spacingD N)^2) hell (by positivity) i).2
  have hcb (i : Fin N) : (cb i).2=0→‖eb i-(cb i).1‖≤rb i :=
    (coefficient_vs_error T pad Cdata cdata s hf hφ ha hb true ell (Bclip*(spacingD N)^2) hell (by positivity) i).1
  have hcbf (i : Fin N) : (cb i).2≠0→ell≤‖cb i‖ :=
    (coefficient_vs_error T pad Cdata cdata s hf hφ ha hb true ell (Bclip*(spacingD N)^2) hell (by positivity) i).2
  have hr (i : Fin N) : 0≤r i := norm_nonneg _
  have hrb (i : Fin N) : 0≤rb i := norm_nonneg _
  have hp (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : j≠i) :
      |P (X i) (X j)-P (Y i) (Y j)-G i j-G j i|≤B'*(Mtot i j+Mtot j i+Rtot i j+Rtot j i) := by
    have hgi := (hTaylor i hi j hj hij).1
    have hgj := (hTaylor j hj i hi hij.symm).1
    rw [hA.I_symm (Y j) (Y i)] at hgj
    have he (i : Fin N) : Y i+stepUnscale N (e i)=X i := stepUnscale_forward_error s (by omega) i
    have hT := (hTaylor i hi j hj hij).2 (e i) (e j)
    rw [he i,he j] at hT
    have hJ : 0≤U*I (Y i) (Y j) := mul_nonneg hU (hA.I_pos _ _)
    have hJ' : 0≤U*I (X i) (X j) := mul_nonneg hU (hA.I_pos _ _)
    have hP1 : |P (Y i) (Y j)|≤B*(U*I (Y i) (Y j)) := by simpa [mul_assoc] using hA.P_bound (Y i) (Y j)
    have hP2 : |P (X i) (X j)|≤B*(U*I (X i) (X j)) := by simpa [mul_assoc] using hA.P_bound (X i) (X j)
    have hGi : ‖g (Y i) (Y j)‖≤B*(U*I (Y i) (Y j))/ell := hgi.trans_eq (by ring)
    have hGj : ‖g (Y j) (Y i)‖≤B*(U*I (Y i) (Y j))/ell := hgj.trans_eq (by ring)
    have hJup (w : ℝ) (hw : 0≤w) : M (Y i) (Y j) w≤B*(U*I (Y i) (Y j))*w :=
      (hA.M_upper _ _ w hw).trans_eq (by ring)
    have hcmp := add_le_add (hcompare i) (hcompare j)
    have hc' : ‖e i‖+‖e j‖≤Λ*(‖eb i‖+‖eb j‖) := hcmp.trans_eq (by ring)
    have H := hLaw ell (U*I (Y i) (Y j)) (U*I (X i) (X j)) hell hJ hJ'
      (M (Y i) (Y j)) (M (X i) (X j)) (hA.M_mono _ _) (hA.M_nonneg _ _) (hA.M_nonneg _ _)
      hJup (hA.M_lower _ _) (hA.M_lower _ _) (P (Y i) (Y j)) (P (X i) (X j)) hP1 hP2
      (g (Y i) (Y j)) (g (Y j) (Y i)) hGi hGj
      (e i) (e j) (eb i) (eb j) (c i) (c j) (cb i) (cb j)
      (r i) (r j) (rb i) (rb j) (hr i) (hr j) (hrb i) (hrb j)
      (hc i) (hcf i) (hc j) (hcf j) (hcb i) (hcbf i) (hcb j) (hcbf j) hc' hT
    refine H.trans_eq ?_
    unfold Mtot Rtot
    rw [hA.M_symm (Y j) (Y i),hA.M_symm (X j) (X i),hA.I_symm (Y j) (Y i),hA.I_symm (X j) (X i)]
    ring
  have H := pair_endpoint_from_rows S P Y X hA.P_symm G Mtot Rtot B' hB' (fun i hi j hj hij=>hp i j hi hj hij)
  have hMtot : offdiagSum S Mtot≤V+Vb := by unfold Mtot;rw [offdiagSum_add];exact add_le_add hcost hcostb
  have hRtot : offdiagSum S Rtot≤Rcap*(∑ i∈S,r i)+Rcap*(∑ i∈S,rb i) := by
    unfold offdiagSum Rtot
    simp only [Finset.sum_add_distrib,← Finset.sum_mul]
    apply add_le_add
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi=> (mul_le_mul_of_nonneg_right (hR i hi) (hr i)).trans_eq (by ring)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi=> (mul_le_mul_of_nonneg_right (hRb i hi) (hrb i)).trans_eq (by ring)
  exact H.trans ((add_le_add hlin (mul_le_mul_of_nonneg_left (add_le_add hMtot hRtot) hB')).trans_eq (by ring))

end RepulsiveChaos.RestartRest
