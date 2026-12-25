module

public import RieszChaos.ProofsB.InfoData.VariantScoreRate
public import CoulombCutoff.Infra.VP.Characteristics

/-! # Exact log-density derivative along another Vlasov characteristic -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- Along the f-characteristic, the time derivative of log g equals the
velocity score of g paired with E_f−E_g. This holds on the closed strip. -/
theorem w1_variant_log_on_characteristic {M : ℕ} {T : ℝ} {α ρ : ℕ → ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hM : 1≤M) {N : ℕ} (hN : 2≤N) {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hΦ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ f)) Φ) {t : ℝ}
    (ht : t∈fixedTimeInterval T) (z : Phase) :
    HasDerivWithinAt (fun s=>Real.log (variantDatumProfile x N s (Φ s 0 z)))
      (inner ℝ (velocityScore (variantDatumProfile x N) t (Φ t 0 z))
        (variantRieszField (α N) (ρ N) χ f t (position (Φ t 0 z)) -
          variantRieszField (α N) (ρ N) χ (variantDatumProfile x N) t (position (Φ t 0 z))))
      (fixedTimeInterval T) t := by
  let I := fixedTimeInterval T
  let g := variantDatumProfile x N
  let X := Φ t 0 z
  let A := variantRieszField (α N) (ρ N) χ f t (position X)
  let A' := variantRieszField (α N) (ρ N) χ g t (position X)
  let F := fun p : ℝ × Phase=>g p.1 p.2
  have h0 : (0:ℝ)∈I := ⟨le_rfl,hx.hT.le⟩
  have htraj : HasDerivWithinAt (fun s=>Φ s 0 z) (velocity X,A) I t :=
    (hΦ.deriv 0 z t).hasDerivWithinAt
  have hp : HasDerivWithinAt (fun s=>((s,Φ s 0 z):ℝ × Phase)) (1,(velocity X,A)) I t :=
    (hasDerivWithinAt_id t I).prodMk htraj
  let J := fderivWithin ℝ F (I×ˢ univ) (t,X)
  have hF : HasFDerivWithinAt F J (I×ˢ univ) (t,X) :=
    (((hx.classical N hN).contDiffOn.differentiableOn one_ne_zero) (t,X)
      ⟨ht,mem_univ X⟩).hasFDerivWithinAt
  have hMap : MapsTo (fun s=>((s,Φ s 0 z):ℝ × Phase)) I (I×ˢ univ) :=
    fun s hs=>⟨hs,mem_univ _⟩
  have hF' : HasDerivWithinAt (fun s=>g s (Φ s 0 z)) (J (1,(velocity X,A))) I t := by
    have H' : HasFDerivWithinAt F J (I×ˢ univ) (t,Φ t 0 z) := hF
    exact H'.comp_hasDerivWithinAt t hp hMap
  have hPos : 0<g t X := hx.positive N hN t ht X
  have H := hF'.log hPos.ne'
  have hJ : J (1,(velocity X,A)) = g t X *
      inner ℝ (velocityScore g t X) (A-A') := w1_variant_vlasov_rate hx hM hN ht X A
  rw [hJ] at H
  convert H using 1
  change inner ℝ (velocityScore g t X) (A-A') =
    g t X * inner ℝ (velocityScore g t X) (A-A') / g t X
  field_simp [hPos.ne']

/-- Integrate the two-profile characteristic identity on the genuine
observation interval. The reference flow is held fixed as the other
profile varies in a parameter. -/
theorem w1_variant_log_characteristic_integral {M : ℕ} {T t : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hM : 1≤M) {N : ℕ} (hN : 2≤N) {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (H : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ f)) Φ)
    (ht : t∈fixedTimeInterval T) (z : Phase) :
    let g := variantDatumProfile x N
    let A (s : ℝ) := inner ℝ (velocityScore g s (Φ s 0 z))
      (variantRieszField (α N) (ρ N) χ f s (position (Φ s 0 z)) - variantRieszField (α N) (ρ N) χ g s (position (Φ s 0 z)))
    IntervalIntegrable A volume 0 t →
    Real.log (g t (Φ t 0 z))=Real.log (g 0 z)+∫ s in (0:ℝ)..t,A s := by
  intro g A hI
  have hsub : Icc 0 t ⊆ fixedTimeInterval T := Icc_subset_Icc_right ht.2
  have hD (s : ℝ) (hs : s∈fixedTimeInterval T) :
      HasDerivWithinAt (fun r=>Real.log (g r (Φ r 0 z))) (A s) (fixedTimeInterval T) s :=
    w1_variant_log_on_characteristic hx hM hN H hs z
  have hcont : ContinuousOn (fun r=>Real.log (g r (Φ r 0 z))) (Icc 0 t) :=
    fun r hr=>(hD r (hsub hr)).continuousWithinAt.mono hsub
  have hd' (s : ℝ) (hs : s∈Ico 0 t) :
      HasDerivWithinAt (fun r=>Real.log (g r (Φ r 0 z))) (A s) (Ici s) s := by
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin (hD s (hsub (Ico_subset_Icc_self hs)))
    exact Icc_mem_nhdsGE_of_mem ⟨hs.1,hs.2.trans_le ht.2⟩
  have hEq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont
    (fun s hs => (hd' s ⟨hs.1.le,hs.2⟩).mono Ioi_subset_Ici_self) hI
  rw [H.self 0 z] at hEq
  linarith


end RieszChaos.ProofsB
