module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureMatrixDyadic
public import ChaosF.Section5.Proofs.FutureOneMean

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S3
open scoped ENNReal

/-- Joint spatial ball mass on the two past times (or any two times in
the half padding). The diagonal bound uses the smaller spatial ball. -/
theorem future_matrix_ball (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C d₀ : ℝ,0<C ∧ 0<d₀ ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ t s : ℝ,t₀+t∈paddedWindow T (pad/2) →
      t₀+s∈paddedWindow T (pad/2) → |t-s|≤d₀ →
      ∀ (x : Phase) (Y R d : ℝ),0<d → d/4≤Y → d/4≤R →
      let J := {z : Phase | ‖(ref E.φ t₀ t x).1-(ref E.φ t₀ t z).1‖≤Y ∧
        ‖(ref E.φ t₀ s x).1-(ref E.φ t₀ s z).1‖≤R}
      (markLaw E.f t₀ J).toReal/(Y^3*R^3)≤C*((d+|t-s|)^3)⁻¹ := by
  obtain ⟨B,d₀,hB,hd₀,hpair⟩ := vp_tm_const T pad Cf cf hp hT
  obtain ⟨M,hM,hvel⟩ := vp_vel_lint cf hcf
  let C := 512*(|Cf| * M*sp_C0+64*B)+1
  have hC : 0<C := by positivity [sp_C0_nonneg]
  refine ⟨C,d₀,hC,hd₀,?_⟩
  intro E hE hET t₀ ht₀ t s ht hs hts x Y R d hd hdY hdR
  have hY : 0<Y := (by positivity : 0<d/4).trans_le hdY
  have hR : 0<R := (by positivity : 0<d/4).trans_le hdR
  have hf : BaseData T pad Cf cf E.f := by rw [← hET]; exact hE.data
  have hφ : ReferenceFlow T pad E.f E.φ := by rw [← hET]; exact hE.flow
  have ht₀W : t₀∈paddedWindow T pad := ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  let μ := markLaw E.f t₀
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData t₀ ht₀W).1
  have ht' : t₀+t∈Icc (-pad/2) (T+pad/2) := ⟨by linarith [ht.1],ht.2.le⟩
  have hs' : t₀+s∈Icc (-pad/2) (T+pad/2) := ⟨by linarith [hs.1],hs.2.le⟩
  let J := {z : Phase | ‖(ref E.φ t₀ t x).1-(ref E.φ t₀ t z).1‖≤Y ∧
      ‖(ref E.φ t₀ s x).1-(ref E.φ t₀ s z).1‖≤R}
  change (μ J).toReal/(Y^3*R^3)≤_
  have hCf := hf.C_pos.le
  have hA : 0≤Cf*M*sp_C0 := by positivity [sp_C0_nonneg]
  have hreal (A : ℝ) (hA : 0≤A) (h : μ J≤ENNReal.ofReal A) : (μ J).toReal≤A := by
    simpa only [ENNReal.toReal_ofReal hA] using (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h
  have h₁ := vp_box_marg T pad Cf cf E.f hf E.φ hφ hp hT t₀ ht₀ t ht' (ref E.φ t₀ t x).1 Y hY.le M hM hvel
  have hJ₁ : μ J≤ENNReal.ofReal (Cf*M*(sp_C0*Y^3)) :=
    (measure_mono (show J⊆{z : Phase | ‖(ref E.φ t₀ t z).1-(ref E.φ t₀ t x).1‖≤Y} from
      fun z hz=>by change ‖(ref E.φ t₀ t z).1-(ref E.φ t₀ t x).1‖≤Y; rw [norm_sub_rev]; exact hz.1)).trans h₁
  have hsmall := hreal _ (by positivity [sp_C0_nonneg]) hJ₁
  have hratio : (μ J).toReal/(Y^3*R^3)≤64*(Cf*M*sp_C0)/(d^3) := by
    calc
      _ ≤ (Cf*M*(sp_C0*Y^3))/(Y^3*R^3) := div_le_div_of_nonneg_right hsmall (by positivity)
      _ = Cf*M*sp_C0/R^3 := by field_simp
      _ ≤ Cf*M*sp_C0/(d/4)^3 := by gcongr
      _ = _ := by ring
  by_cases hdist : |t-s|≤d
  · have hdC : 512*(Cf*M*sp_C0)≤C := by unfold C; rw [abs_of_nonneg hCf]; nlinarith
    rw [← div_eq_mul_inv]
    refine hratio.trans ?_
    apply (div_le_div_iff₀ (by positivity : 0<d^3) (by positivity : 0<(d+|t-s|)^3)).mpr
    calc
      _ ≤ 64*(Cf*M*sp_C0)*(2*d)^3 := by gcongr; linarith
      _ = (512*(Cf*M*sp_C0))*d^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdC (by positivity)
  · have hdist' : d < |t-s| := lt_of_not_ge hdist
    have hne : t≠s := by intro he; simp [he] at hdist'; linarith
    have hp := vp_pair_any T pad Cf cf E.f hf E.φ hφ hp hT B d₀ (hpair E.f hf E.φ hφ) t₀ ht₀ t s ht hs hne hts
      (ref E.φ t₀ t x).1 (ref E.φ t₀ s x).1 Y R hY hR
    have hJ₂ : μ J≤ENNReal.ofReal (B*((2*Y)^3*(2*R)^3/|t-s|^3)) :=
      (measure_mono (show J⊆{z : Phase | ‖(ref E.φ t₀ t z).1-(ref E.φ t₀ t x).1‖≤Y} ∩
          {z : Phase | ‖(ref E.φ t₀ s z).1-(ref E.φ t₀ s x).1‖≤R} from
          fun z hz=>⟨by change ‖(ref E.φ t₀ t z).1-(ref E.φ t₀ t x).1‖≤Y; rw [norm_sub_rev]; exact hz.1,
            by change ‖(ref E.φ t₀ s z).1-(ref E.φ t₀ s x).1‖≤R; rw [norm_sub_rev]; exact hz.2⟩)).trans hp
    have hlarge := hreal _ (by positivity) hJ₂
    have hratio' : (μ J).toReal/(Y^3*R^3)≤64*B/|t-s|^3 := by
      refine (div_le_div_of_nonneg_right hlarge (by positivity)).trans_eq ?_
      field_simp; ring
    rw [← div_eq_mul_inv]
    refine hratio'.trans ?_
    apply (div_le_div_iff₀ (by positivity : 0 < |t-s|^3) (by positivity : 0<(d+|t-s|)^3)).mpr
    have hBC : 512*B≤C := by unfold C; linarith [show 0≤|Cf| * M*sp_C0 by positivity [sp_C0_nonneg]]
    calc
      _ ≤ 64*B*(2*|t-s|)^3 := by gcongr; linarith
      _ = (512*B)*|t-s|^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBC (by positivity)

end ChaosF.Proofs
