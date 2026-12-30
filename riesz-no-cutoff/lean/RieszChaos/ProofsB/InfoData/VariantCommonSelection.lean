module
public import RieszChaos.ProofsB.InfoData.VariantSelectedProfile
public import RieszChaos.ProofsB.InfoData.VariantDatumCongr

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology

/-- Select the common global datum without assuming measurability of
an arbitrary choice of nonlinear solutions. Uniform log stability
makes its profiles jointly continuous in the total perturbation. -/
theorem w1_variant_common_selection :
    ∃ Q : ℝ,0≤Q ∧
    ∀ {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Nonempty Ω]
      (M : ℕ) (T L R K A B : ℝ) (α ρ : ℕ→ℝ) (χ : ℝ→ℝ),
      0<T→0<L→0≤R→0≤K→0≤A→0≤B→VariantTailCutoff χ→
      (∀ N≥2,1<α N ∧ α N≤2)→(∀ N≥2,0≤ρ N)→
      Q*A*B*Real.exp ((1+K*L)*T)*T≤1/2→
      ∀ (u : Ω→BoundedContinuousFunction Phase ℝ),Continuous u→
      ∀ (P : ∀ ω,W1VariantSelectedProfile M T L R K A B α ρ χ (u ω)),
        ∃ (x : Ω→VariantDatumRaw) (S : (N : ℕ)→ℝ → Config N → Config N),
          (∀ ω,IsFiniteVariantDatum M T α ρ χ (x ω)) ∧
          (∀ ω,variantDatumInitial (x ω)=w1VariantCommonInitial L (u ω)) ∧
          (∀ ω,variantDatumFlows (x ω)=S) ∧
          (∀ ω,∀ P' : W1VariantSelectedProfile M T L R K A B α ρ χ (u ω),
            ∀ N≥2,∀ t∈fixedTimeInterval T,variantDatumProfile (x ω) N t=variantDatumProfile P'.x N t) ∧
          ∀ N choice t,Measurable (fun ω=>variantDatumAffinity (x ω) N choice t) := by
  obtain ⟨Q,hQ,H⟩ := w1_variant_selected_compare
  refine ⟨Q,hQ,?_⟩
  intro Ω _ _ _ hnon M T L R K A B α ρ χ hT hL hR hK hA hB hχ hα hρ hsmall u hu P
  classical
  let ω₀ : Ω := Classical.choice hnon
  let S := variantDatumFlows (P ω₀).x
  let τ (t : ℝ) := max 0 (min T t)
  have hτ (t : ℝ) : τ t∈fixedTimeInterval T :=
    ⟨le_max_left _ _,max_le hT.le (min_le_left _ _)⟩
  have heτ (t : ℝ) (ht : t∈fixedTimeInterval T) : τ t=t := by
    unfold τ
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let prof (ω : Ω) (N : ℕ) (t : ℝ) : Phase→ℝ :=
    if 2≤N then variantDatumProfile (P ω).x N (τ t) else fixedW
  let x (ω : Ω) : VariantDatumRaw := (w1VariantCommonInitial L (u ω),prof ω,S)
  have he (ω : Ω) (N : ℕ) (hN : 2≤N) (t : ℝ) : variantDatumProfile (x ω) N t=variantDatumProfile (P ω).x N (τ t) := by
    simp [x,prof,variantDatumProfile,hN]
  have he' (ω : Ω) (N : ℕ) (hN : 2≤N) (t : ℝ) (ht : t∈fixedTimeInterval T) :
      variantDatumProfile (x ω) N t=variantDatumProfile (P ω).x N t := by
    rw [he ω N hN t,heτ t ht]
  have hvalid (ω : Ω) : IsFiniteVariantDatum M T α ρ χ (x ω) :=
    w1_variant_finite_congr (P ω).valid (P ω).initial.symm (he' ω) (fun N hN=>(P ω₀).valid.flows N hN)
  have hcmp := H M T L R K A B α ρ χ hT.le hL hR hK hA hB hχ hα hρ hsmall
  refine ⟨x,S,hvalid,fun _=>rfl,fun _=>rfl,?_,?_⟩
  · intro ω P' N hN t ht
    rw [he' ω N hN t ht]
    funext z
    have HH := hcmp (u ω) (u ω) (P ω) P' N hN t ht z
    rw [sub_self,norm_zero,mul_zero] at HH
    have heq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm HH (abs_nonneg _)))
    exact Real.log_injOn_pos ((P ω).valid.positive N hN t ht z) (P'.valid.positive N hN t ht z) heq
  · intro N choice t
    by_cases hN : 2≤N
    · have hJ (s : ℝ) (hs : s∈fixedTimeInterval T) :
          Continuous (fun p : Ω×Phase=>variantDatumProfile (P p.1).x N s p.2) := by
        apply w1_variant_joint_family_continuity u hu
          (fun ω=>variantDatumProfile (P ω).x N s)
          (fun ω=>(P ω).valid.positive N hN s hs)
          (fun ω=>((P ω).valid.contDiff_time N hN s hs).continuous) (C:=4) (by norm_num)
        intro ω ω' z
        exact hcmp (u ω) (u ω') (P ω) (P ω') N hN s hs z
      have hF (s : ℝ) : Measurable (fun p : Ω×Phase=>variantDatumProfile (x p.1) N s p.2) := by
        have heq : (fun p : Ω×Phase=>variantDatumProfile (x p.1) N s p.2) =
          fun p=>variantDatumProfile (P p.1).x N (τ s) p.2 := by
          funext p
          rw [he p.1 N hN s]
        rw [heq]
        exact (hJ (τ s) (hτ s)).measurable
      have hQ : Measurable (fun p : Ω×Phase=>fixedQ choice (variantDatumProfile (x p.1) N) N t p.2) := by
        cases choice
        · exact hF t
        · exact (measurable_const.mul (hF t)).add (measurable_const.mul (fixedW_measurable.comp measurable_snd))
      have hp (ω : Ω) (z : Phase) : 0≤variantDatumProfile (x ω) N 0 z := (hvalid ω).positive N hN 0 ⟨le_rfl,hT.le⟩ z |>.le
      have hqp (ω : Ω) (z : Phase) : 0≤fixedQ choice (variantDatumProfile (x ω) N) N t z :=
        fixedQ_nonneg choice (fun z=>by rw [he ω N hN t]; exact ((P ω).valid.positive N hN (τ t) (hτ t) z).le) z
      exact w1_variant_affinity_family_measurable (S N) ((P ω₀).valid.flows N hN)
        (fun ω=>variantDatumProfile (x ω) N) choice t (hF 0) hQ hp hqp
    · have H : (fun ω=>variantDatumAffinity (x ω) N choice t)=
        fun _=>fixedAffinity N choice (S N) (fun _=>fixedW) t := by
        funext ω
        unfold variantDatumAffinity
        have heq : variantDatumProfile (x ω) N=fun _=>fixedW := by
          funext s
          simp [variantDatumProfile,x,prof,hN]
        rw [heq]
        rfl
      rw [H]
      exact measurable_const

end RieszChaos.ProofsB
