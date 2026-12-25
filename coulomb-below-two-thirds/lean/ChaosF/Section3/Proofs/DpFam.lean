module

public import ChaosF.Section3.Proofs.DpPick

/-! # Part F, Section 3: the family of recipients with partners in one dyadic triple (prefix `dp_`)

`dp_Fam D H t lg lf lU b' M R uj Pn τ`: for every recipient `j ∈ R` (not secondary, not in `O`, with the
launch time `uj j ∈ [0, t]` before its entry), the partner set `Pn j` is a `DpPartners` set for the triple
`(lg, lf, lU)` with the distance bound `b'` and the count `M`, with partner times `τ j i`.
The family is monotone in the distance bound `b'`, in the count `M` (downwards) and in the recipients `R`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The recipients `R` of the triple `(lg, lf, lU)` with the partner sets `Pn j` and the partner times `τ j`. -/
structure dp_Fam (D : Block N) (H : Entries N) (t : ℝ) (lg lf lU : ℕ) (b' M : ℝ) (R : Finset (Fin N))
    (uj : Fin N → ℝ) (Pn : Fin N → Finset (Fin N)) (τ : Fin N → Fin N → ℝ) : Prop where
  hkind : ∀ j ∈ R, D.kind j ≠ .secondary
  hout : ∀ j ∈ R, j ∉ D.O
  htime : ∀ j ∈ R, uj j ∈ Icc 0 t
  hentry : ∀ j ∈ R, uj j ≤ H.entry D j
  hpart : ∀ j ∈ R, DpPartners D H j (uj j) lg lf lU b' M (Pn j) (τ j)

namespace dp_Fam

variable {D : Block N} {H : Entries N} {t : ℝ} {lg lf lU : ℕ} {b' M : ℝ} {R : Finset (Fin N)}
  {uj : Fin N → ℝ} {Pn : Fin N → Finset (Fin N)} {τ : Fin N → Fin N → ℝ}

/-- Monotone in the distance bound. -/
lemma mono_b (h : dp_Fam D H t lg lf lU b' M R uj Pn τ) {b'' : ℝ} (hb : b' ≤ b'') :
    dp_Fam D H t lg lf lU b'' M R uj Pn τ where
  hkind := h.hkind
  hout := h.hout
  htime := h.htime
  hentry := h.hentry
  hpart j hj := { h.hpart j hj with close := fun i hi => ((h.hpart j hj).close i hi).trans hb }

/-- Monotone in the count, downwards. -/
lemma mono_M (h : dp_Fam D H t lg lf lU b' M R uj Pn τ) {M' : ℝ} (hM : M' ≤ M) :
    dp_Fam D H t lg lf lU b' M' R uj Pn τ where
  hkind := h.hkind
  hout := h.hout
  htime := h.htime
  hentry := h.hentry
  hpart j hj := { h.hpart j hj with card := hM.trans (h.hpart j hj).card }

/-- Monotone in the recipients: a subfamily is a family. -/
lemma mono_R (h : dp_Fam D H t lg lf lU b' M R uj Pn τ) {R' : Finset (Fin N)} (hR : R' ⊆ R) :
    dp_Fam D H t lg lf lU b' M R' uj Pn τ where
  hkind j hj := h.hkind j (hR hj)
  hout j hj := h.hout j (hR hj)
  htime j hj := h.htime j (hR hj)
  hentry j hj := h.hentry j (hR hj)
  hpart j hj := h.hpart j (hR hj)

end dp_Fam

end ChaosF.Proofs

end
