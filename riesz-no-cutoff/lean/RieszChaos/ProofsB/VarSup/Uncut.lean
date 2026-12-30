module

public import RieszChaos.ProofsB.VarSup.PicardSlices
public import RieszChaos.ProofsB.VarSup.PicardModulus
public import RieszChaos.ProofsB.VarSup.Conclusion
public import RieszChaos.ProofsB.VarSup.ParamMeas
public import RieszChaos.ProofsB.VarSup.SmoothMeas

/-! # Select one smooth datum for both likelihood tests -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Function

namespace VarSupPicard

noncomputable def weight (N : ℕ) (mixed : Bool) : ℝ :=
  if mixed then (N:ℝ)⁻¹ else 0

theorem weight_spec (N : ℕ) (hN : 2 ≤ N) (i : Bool) :
    weight N i ∈ Icc 0 1 ∧ weight N i ≤ (N:ℝ)⁻¹ := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  cases i
  · exact ⟨⟨le_rfl, zero_le_one⟩,inv_nonneg.mpr (Nat.cast_nonneg N)⟩
  · exact ⟨⟨inv_nonneg.mpr (Nat.cast_nonneg N),inv_le_one_of_one_le₀ hn⟩,le_rfl⟩

/-- A time-uniform likelihood test for the complete configuration. -/
noncomputable def event (T : ℝ) (S : Flow) (f : Profile) (q : ℝ → Phase → ℝ)
    (N : ℕ) (u : ℝ) :=
  ⨆ t : Icc (T/2) T,
    let F := particleLaw (S N) (f 0) t.1
    let Q := initialProductLaw (q t.1) N
    F.real {z | Real.log ((F.rnDeriv Q z).toReal) ≤ u}

set_option maxHeartbeats 380000 in
/-- Choose the same profile for all large N and both comparison laws.
The positive time is chosen independently of the sample size. -/
theorem Selection.outcome {α D : ℝ} (s : Selection α D)
    (hα : 2 < α ∧ α < 3) (W : Phase → ℝ)
    (hw : IsPositiveProbabilityDensity W) (hm : Measurable W) (S : Flow)
    (hS : ∀ N, 2 ≤ N → IsRieszParticleFlow α (S N)) :
    ∃ (κ r K : ℝ) (f : Profile) (N₀ : ℕ), Certificate α κ f S ∧
      0 < r ∧ 0 < K ∧ 2 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ i : Bool, event (κ+1) S f
        (fun t z => (1-weight N i)*f t z + weight N i*W z) N (varSupThreshold r N) ≤
          K * Real.exp (-varSupThreshold r N) := by
  have hL := zero_lt_one.trans_le s.d.hL
  have hT : 0 < s.T - 1 + 1 := by simpa using s.hT.1
  obtain ⟨T,hT',l,C,b,hl,hC,hb,m₀,hI⟩ :=
    varSup_active_information hα hT (s.K*s.d.L) (s.W 0 8) s.R (2*s.d.L)
      s.c (s.A+1) s.J s.d (mul_nonneg s.hK hL.le) (s.hW 0 8) s.hR (by positivity)
      s.hc (by linarith [s.hA]) s.hJ s.slices W hw hm weight weight_spec
  have htime : T ∈ Ioc 0 s.T := by simpa using hT'
  have hJ := zero_lt_one.trans_le s.hJ
  let u (p : VarSupParams) := varSupDatum s.d.L (varSupSeries p)
  let q := varSupReference W weight s.f
  have hcert (p) (hp : VarSupBox varSupEll D p) :=
    s.certificate hS htime hp
  have hmid (t : ℝ) (ht : t ∈ Icc (T/2) T) : t ∈ Icc 0 (T-1+1) := by
    rw [sub_add_cancel]
    exact ⟨by linarith [ht.1,htime.1],ht.2⟩
  have h0 (p) (hp : VarSupBox varSupEll D p) :
      IsPositiveProbabilityDensity (u p) ∧ Measurable (u p) := by
    change IsPositiveProbabilityDensity (varSupDatum s.d.L (varSupSeries p)) ∧ _
    simpa only [u,s.initial] using (hcert p hp).density
      (t := 0) ⟨le_rfl, (hcert p hp).hT.le⟩
  have hq (p) (hp : VarSupBox varSupEll D p) N (hN : 2 ≤ N) i t (ht : t ∈ Icc (T/2) T) :
      IsPositiveProbabilityDensity (q N i t p) ∧ Measurable (q N i t p) :=
    (hcert p hp).mixed hw hm (weight_spec N hN i).1 (hmid t ht)
  have hmeas (N : ℕ) (hN : 2 ≤ N) (i : Bool) (t) (ht : t ∈ Icc (T/2) T) :
      Measurable (varSupAffinity S u q N i t) := by
    refine varSup_affinity_meas S u q N i t (hS N hN)
      (varSup_datum_meas s.d.L) ?_ (varSup_datum_nonneg s.d.L)
    have htm : t ∈ Ioc 0 s.T := ⟨by linarith [htime.1,ht.1],ht.2.trans htime.2⟩
    exact (measurable_const.mul (s.meas htm)).add
      (measurable_const.mul (hm.comp measurable_snd))
  have hmod (p) (hp : VarSupBox varSupEll D p) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ i,
      ∀ t ∈ Icc (T/2) T, ∀ t' ∈ Icc (T/2) T,
      |varSupAffinity S u q N i t p - varSupAffinity S u q N i t' p| ≤
        K * Real.sqrt (N * |t-t'|) := by
    obtain ⟨K,hK,hmod⟩ := (hcert p hp).modulus hα hw hm
    refine ⟨K,hK,?_⟩
    intro N hN i t ht t' ht'
    have he := hmod N hN _ (weight_spec N hN i).1 t (hmid t ht) t' (hmid t' ht')
    rw [s.initial] at he
    exact he
  obtain ⟨r,K,p,N₀,hr,hK,hn,hp,H⟩ := varSup_conclusion S u q m₀ hα.1 htime.1
    hl hC hb (by positivity) hS h0 hq hmeas hmod hI
  refine ⟨T-1,r,K,s.f p,N₀,hcert p hp,hr,hK,hn,?_⟩
  intro N hN i
  rw [sub_add_cancel]
  unfold event
  simp only [s.initial]
  exact H N hN i

end VarSupPicard
end RieszChaos.ProofsB
