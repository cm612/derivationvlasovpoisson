module

public import RieszChaos.ProofsB.InfoData.AffinityRate
public import RieszChaos.ProofsB.Dense.ShortFrame

/-! # Exact log-density derivative along another Vlasov characteristic -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- Along the f-characteristic, the time derivative of log g equals the
velocity score of g paired with E_f−E_g. This holds on the closed strip. -/
theorem dense_log_on_vlasov_characteristic {T : ℝ} {x : FixedDatumRaw}
    (hx : IsFiniteFixedDatum 1 T x) {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hΦ : DenseShortFrame 2 T f Φ) {t : ℝ}
    (ht : t∈fixedTimeInterval T) (z : Phase) :
    HasDerivWithinAt (fun s=>Real.log (fixedDatumProfile x s (Φ s 0 z)))
      (inner ℝ (velocityScore (fixedDatumProfile x) t (Φ t 0 z))
        (rieszField 2 f t (position (Φ t 0 z)) -
          rieszField 2 (fixedDatumProfile x) t (position (Φ t 0 z))))
      (fixedTimeInterval T) t := by
  let I := fixedTimeInterval T
  let g := fixedDatumProfile x
  let X := Φ t 0 z
  let A := rieszField 2 f t (position X)
  let A' := rieszField 2 g t (position X)
  let F := fun p : ℝ × Phase=>g p.1 p.2
  have h0 : (0:ℝ)∈I := ⟨le_rfl,hx.hT.le⟩
  have htraj : HasDerivWithinAt (fun s=>Φ s 0 z) (velocity X,A) I t :=
    hΦ.deriv t ht 0 h0 z
  have hp : HasDerivWithinAt (fun s=>((s,Φ s 0 z):ℝ × Phase)) (1,(velocity X,A)) I t :=
    (hasDerivWithinAt_id t I).prodMk htraj
  let J := fderivWithin ℝ F (I×ˢ univ) (t,X)
  have hF : HasFDerivWithinAt F J (I×ˢ univ) (t,X) :=
    ((hx.classical.contDiffOn.differentiableOn one_ne_zero) (t,X)
      ⟨ht,mem_univ X⟩).hasFDerivWithinAt
  have hMap : MapsTo (fun s=>((s,Φ s 0 z):ℝ × Phase)) I (I×ˢ univ) :=
    fun s hs=>⟨hs,mem_univ _⟩
  have hF' : HasDerivWithinAt (fun s=>g s (Φ s 0 z)) (J (1,(velocity X,A))) I t := by
    have H' : HasFDerivWithinAt F J (I×ˢ univ) (t,Φ t 0 z) := hF
    exact H'.comp_hasDerivWithinAt t hp hMap
  have hPos : 0<g t X := hx.positive t ht X
  have H := hF'.log hPos.ne'
  have hJ : J (1,(velocity X,A)) = g t X *
      inner ℝ (velocityScore g t X) (A-A') := w1_fixed_vlasov_rate hx ht X A
  rw [hJ] at H
  convert H using 1
  change inner ℝ (velocityScore g t X) (A-A') =
    g t X * inner ℝ (velocityScore g t X) (A-A') / g t X
  field_simp [hPos.ne']

end RieszChaos.ProofsB
