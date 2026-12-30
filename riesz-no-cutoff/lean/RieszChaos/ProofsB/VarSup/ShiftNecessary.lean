module

public import RieszChaos.ProofsB.VarSup.ShiftStrict
public import RieszChaos.ProofsB.VarSup.ShiftRestrict
public import RieszChaos.ProofsB.VarSup.ShiftFixes
public import RieszChaos.ProofsB.VarSup.ShiftIdentify
public import RieszChaos.ProofsB.VarSup.ShiftContinuity
public import RieszChaos.ProofsB.VarSup.ShiftCompact

/-! # Uniform necessity for the shifted Gaussian comparison (TeX 158–166) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Asymptotics
open scoped Topology InnerProduct

/-- At any strictly positive limiting fraction the Gaussian covariance
would have to be the identity. -/
theorem varSup_shift_fraction {μ : Measure Phase} [IsFiniteMeasure μ]
    (B : CountableCentredBasis μ)
    (A : ℕ → centredL2 μ →L[ℝ] centredL2 μ) (C : centredL2 μ →L[ℝ] centredL2 μ)
    (r : ℕ → ℝ) (d : ℝ) (hd : 0 < d)
    (ν : ℕ → Measure (ℕ → ℝ)) (η : Measure (ℕ → ℝ))
    (hν : ∀ n, GaussianCoordinateLaw B.b (1 + r n • (A n - 1)) (ν n))
    (hη : GaussianCoordinateLaw B.b 1 η)
    (hA : Tendsto A atTop (𝓝 C)) (hr : Tendsto r atTop (𝓝 d))
    (htv : Tendsto (fun n => tvDistPaper (ν n) η) atTop (𝓝 0)) : C = 1 := by
  have hlim : Tendsto (fun n => 1 + r n • (A n - 1)) atTop (𝓝 (1 + d • (C - 1))) :=
    tendsto_const_nhds.add (hr.smul (hA.sub_const _))
  have h := varSup_shift_identify B _ _ ν η hν hη hlim htv
  have hz : d • (C-1) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  apply sub_eq_zero.mp
  calc
    C - 1 = d⁻¹ • (d • (C-1)) := by rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    _ = 0 := by
      rw [hz]
      apply ContinuousLinearMap.ext
      intro x
      change d⁻¹ • (0 : centredL2 μ) = 0
      exact smul_zero _

/-- Uniform necessity of a vanishing sample fraction. Only convergence
along subsequences with nonempty samples is needed, so the supremum
in the TV comparison may start at one. -/
theorem varSup_shift_necessary {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : 1 < α ∧ α < 2) (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (s t : ℕ → ℝ) (hs : ∀ n, s n ∈ Icc 0 T) (ht : ∀ n, t n ∈ Icc 0 T)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ n, δ ≤ t n - s n)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    letI := D.finiteMeasure
    let μ := vlasovMeasure f 0
    ∀ (C : processTimeInterval T → processTimeInterval T → centredL2 μ →L[ℝ] centredL2 μ),
    (∀ a b, ∀ x : centredL2 μ, (C a b x : Lp ℝ 2 μ) =
      (D.Ufam b a * (D.Ufam b a)†) x) →
    ∀ (ν : ℕ → Measure (ℕ → ℝ)) (η : Measure (ℕ → ℝ)),
    (∀ n, GaussianCoordinateLaw B.b
      (1 + ((k n : ℝ) / (n : ℝ)) • (C ⟨s n,hs n⟩ ⟨t n,ht n⟩ - 1)) (ν n)) →
    GaussianCoordinateLaw B.b 1 η →
    (∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, 1 ≤ k (φ n)) →
      Tendsto (fun n => tvDistPaper (ν (φ n)) η) atTop (𝓝 0)) →
    (fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  let _ := D.finiteMeasure
  intro μ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  intro C hC ν η hν hη htv
  by_contra hbad
  obtain ⟨φ,a,b,d,hφ,hkφ,ha',hb',hgap',hd,hsa,htb,hdlim⟩ :=
    varSup_shift_compact s t hs ht hgap k hk hbad
  let A := fun n => C ⟨s (φ n),hs (φ n)⟩ ⟨t (φ n),ht (φ n)⟩
  let L := C ⟨a,ha'⟩ ⟨b,hb'⟩
  let U := fun n => D.Ufam (t (φ n)) (s (φ n))
  let V := D.Ufam b a
  have hu : Tendsto U atTop (𝓝 V) := by
    have hp : Tendsto (fun n => (s (φ n),t (φ n))) atTop
        (𝓝[Icc 0 T ×ˢ Icc 0 T] (a,b)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hsa.prodMk_nhds htb,Eventually.of_forall fun n => ⟨hs _,ht _⟩⟩
    exact ((varSup_shift_continuous hf D) (a,b) ⟨ha',hb'⟩).tendsto.comp hp
  have hlim := varSup_shift_restrict U V A L hu
    (fun n => hC ⟨s (φ n),hs (φ n)⟩ ⟨t (φ n),ht (φ n)⟩) (hC ⟨a,ha'⟩ ⟨b,hb'⟩)
  have hv := varSup_shift_strict hf ha D ha' hb' (sub_pos.mp (hδ.trans_le hgap'))
  have hfix := varSup_shift_fixes D (mem_profileTimeInterval_of_mem_processTimeInterval ha')
    (mem_profileTimeInterval_of_mem_processTimeInterval hb')
  have hne : L ≠ 1 := varSup_shift_restrict_ne_one V L (hC ⟨a,ha'⟩ ⟨b,hb'⟩) (hfix 1) hv
  exact hne (varSup_shift_fraction B A L _ d hd (ν ∘ φ) η
    (fun n => hν (φ n)) hη hlim hdlim (htv φ hφ hkφ))

end RieszChaos.ProofsB
