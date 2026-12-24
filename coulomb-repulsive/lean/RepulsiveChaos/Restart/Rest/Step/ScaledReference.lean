module
public import RepulsiveChaos.Restart.Infra.FlowC11
public import RepulsiveChaos.Step.Rest.ScaledError
public import RepulsiveChaos.Restart.Defs

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- The C11 derivative estimate gives a uniform Lipschitz estimate in the
step-scaled coordinates, in either orientation. No bound on the base
positions or absolute velocities is used. -/
theorem scaled_reference_lipschitz (T pad Cdata cdata : ℝ) :
    ∃ Λ : ℝ, 1≤Λ ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t u : ℝ, t∈paddedWindow T pad → u∈paddedWindow T pad →
    ∀ D : ℝ, 0<D → D≤1 → |u-t|≤D → ∀ z z' : Phase,
      ‖((D⁻¹ • ((φ u t z).1-(φ u t z').1),(φ u t z).2-(φ u t z').2) : Phase)‖≤
        Λ*‖((D⁻¹ • (z.1-z'.1),z.2-z'.2) : Phase)‖ := by
  obtain ⟨L,hL,hFlow⟩ := reference_flow_C11 T pad Cdata cdata
  refine ⟨2*L+1,by linarith,?_⟩
  intro f hf φ hφ t u ht hu D hD hD1 hlen z z'
  obtain ⟨hdiff,hder,_⟩ := hFlow f hf φ hφ t ht u hu (hlen.trans hD1)
  let h := z-z'
  let X := fun s : ℝ => z'+s • h
  let F := fun s : ℝ => (φ u t (X s)).1
  let G := fun s : ℝ => (φ u t (X s)).2
  have hX (s : ℝ) : HasDerivAt X h s := by
    simpa [X] using (((hasDerivAt_id s).smul_const h).const_add z')
  have hF (s : ℝ) : HasDerivAt F (fderiv ℝ (φ u t) (X s) h).1 s :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s ((hdiff _).hasFDerivAt.comp_hasDerivAt s (hX s))
  have hG (s : ℝ) : HasDerivAt G (fderiv ℝ (φ u t) (X s) h).2 s :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s ((hdiff _).hasFDerivAt.comp_hasDerivAt s (hX s))
  have hF' := Convex.norm_image_sub_le_of_norm_deriv_le (f:=F) (C:=L*(‖h.1‖+|u-t| *‖h.2‖))
    (fun s hs=>(hF s).differentiableAt) (fun s hs=>by rw [(hF s).deriv];exact (hder (X s) h).1)
    (convex_Icc (0:ℝ) 1) (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
  have hG' := Convex.norm_image_sub_le_of_norm_deriv_le (f:=G) (C:=L*‖h‖)
    (fun s hs=>(hG s).differentiableAt) (fun s hs=>by rw [(hG s).deriv];exact (hder (X s) h).2)
    (convex_Icc (0:ℝ) 1) (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
  have hX0 : X 0=z' := by simp [X]
  have hX1 : X 1=z := by simp [X,h]
  unfold F at hF'
  unfold G at hG'
  rw [hX0,hX1] at hF' hG'
  norm_num at hF' hG'
  let M := ‖((D⁻¹ • (z.1-z'.1),z.2-z'.2) : Phase)‖
  have hM : 0≤M := norm_nonneg _
  have hx : ‖h.1‖≤D*M := by
    have hh : ‖D⁻¹ • (z.1-z'.1)‖≤M := le_max_left _ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hD.le),← div_eq_inv_mul] at hh
    change ‖z.1-z'.1‖/D≤M at hh
    exact ((div_le_iff₀ hD).mp hh).trans_eq (by ring)
  have hv : ‖h.2‖≤M := le_max_right _ _
  have hh : ‖h‖≤M := max_le (hx.trans (mul_le_of_le_one_left hM hD1)) hv
  rw [Prod.norm_def]
  apply max_le
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hD.le),← div_eq_inv_mul]
    apply (div_le_iff₀ hD).mpr
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hx (mul_le_mul hlen hv (norm_nonneg _) hD.le)) hL.le
    nlinarith only [hF',h1,mul_nonneg hD.le hM]
  · have h1 := mul_le_mul_of_nonneg_left hh hL.le
    nlinarith only [hG',h1,mul_nonneg hL.le hM,hM]

/-- Forward and backward final scaled errors are uniformly comparable.
The inverse reference map sends the backward base point to the forward
physical start, so only reference flow Lipschitz continuity is needed. -/
theorem forward_backward_error (T pad Cdata cdata : ℝ) :
    ∃ Λ : ℝ, 1≤Λ ∧ ∀ N : ℕ, ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata →
      ∀ i : Fin N,
      ‖scaledError s false s.b i‖≤Λ*‖scaledError s true s.a i‖ ∧
      ‖scaledError s true s.a i‖≤Λ*‖scaledError s false s.b i‖ := by
  obtain ⟨L,hL,hLip⟩ := scaled_reference_lipschitz T pad Cdata cdata
  refine ⟨L,hL,?_⟩
  intro N s hs i
  obtain ⟨hN,hδ,hδ',hσ,hσ',ht,hf,hφ,hinit,ha,hb,hlen⟩ := hs
  have hD : 0<spacingD N := spacingD_pos (by omega)
  have hD1 : spacingD N≤1 := spacingD_le_one N (by omega)
  have hlenD : s.b-s.a≤spacingD N := hlen.trans ((mul_le_of_le_one_left (mul_nonneg ht.1.le hD.le) ht.2.2.2.1).trans (mul_le_of_le_one_left hD.le ht.2.1))
  have ha' := stop_padded hf ha
  have hb' := stop_padded hf ⟨ha.1.trans hb.1,hb.2⟩
  have he₁ : s.φ s.b s.a (s.φ s.a s.b (physical s s.b i))=physical s s.b i := by
    rw [hφ.1.comp s.b hb' s.a ha' s.b hb',hφ.1.self s.b hb']
  have he₂ : s.φ s.a s.b (s.φ s.b s.a (physical s s.a i))=physical s s.a i := by
    rw [hφ.1.comp s.a ha' s.b hb' s.a ha',hφ.1.self s.a ha']
  have h1 := hLip s.f hf s.φ hφ s.a s.b ha' hb' (spacingD N) hD hD1 (by rwa [abs_of_nonneg (sub_nonneg.mpr hb.1)]) (physical s s.a i) (s.φ s.a s.b (physical s s.b i))
  have h2 := hLip s.f hf s.φ hφ s.b s.a hb' ha' (spacingD N) hD hD1 (by rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hb.1)]) (physical s s.b i) (s.φ s.b s.a (physical s s.a i))
  rw [he₁] at h1
  rw [he₂] at h2
  constructor
  · simpa [scaledError,refStep,stepLaunch,Prod.norm_def,norm_smul,norm_sub_rev] using h1
  · simpa [scaledError,refStep,stepLaunch,Prod.norm_def,norm_smul,norm_sub_rev] using h2

end RepulsiveChaos.RestartRest
