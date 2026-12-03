/-!
  Residual/Kernel/RefTy.lean
  =============================
  Orthogonal product decomposition for refined structural types: `RefTy S R = Shape × List Ref`.

  Layer: `Kernel` (zero internal imports).
-/

namespace Residual

/-- Structural type system equipped with a sound intersection (`meet`). -/
structure ShapeSystem (V S : Type) where
  hasShape      : V → S → Prop
  meet          : S → S → S
  hasShape_meet : ∀ v s₁ s₂, hasShape v (meet s₁ s₂) ↔ hasShape v s₁ ∧ hasShape v s₂

/-- Logical refinement or brand predicate over values `V`. -/
structure RefSystem (V R : Type) where
  satisfies : V → R → Prop

/-- Refined structural type factored into one structural `shape` and a list of `refs`. -/
structure RefTy (S R : Type) where
  shape : S
  refs  : List R
  deriving DecidableEq, Repr

def HasRefTy {V S R : Type} (SS : ShapeSystem V S) (RS : RefSystem V R)
    (v : V) (τ : RefTy S R) : Prop :=
  SS.hasShape v τ.shape ∧ ∀ r ∈ τ.refs, RS.satisfies v r

def RefTy.meet {V S R : Type} (SS : ShapeSystem V S)
    (τ₁ τ₂ : RefTy S R) : RefTy S R where
  shape := SS.meet τ₁.shape τ₂.shape
  refs  := τ₁.refs ++ τ₂.refs

/-- Component-wise intersection `(S₁ ⊓ S₂, R₁ ++ R₂)` is exact. -/
theorem hasRefTy_meet {V S R : Type} (SS : ShapeSystem V S) (RS : RefSystem V R)
    (v : V) (τ₁ τ₂ : RefTy S R) :
    HasRefTy SS RS v (τ₁.meet SS τ₂) ↔ HasRefTy SS RS v τ₁ ∧ HasRefTy SS RS v τ₂ := by
  unfold HasRefTy RefTy.meet
  rw [SS.hasShape_meet]
  exact ⟨fun ⟨⟨hs₁, hs₂⟩, hrefs⟩ =>
           ⟨⟨hs₁, fun r hr => hrefs r (List.mem_append_left τ₂.refs hr)⟩,
            ⟨hs₂, fun r hr => hrefs r (List.mem_append_right τ₁.refs hr)⟩⟩,
         fun ⟨⟨hs₁, hr₁⟩, ⟨hs₂, hr₂⟩⟩ =>
           ⟨⟨hs₁, hs₂⟩, fun r hr => by
             rcases List.mem_append.mp hr with h1 | h2
             · exact hr₁ r h1
             · exact hr₂ r h2⟩⟩

/-- Erasing refinements preserves the underlying structural shape. -/
theorem eraseRef_sound {V S R : Type} (SS : ShapeSystem V S) (RS : RefSystem V R)
    (v : V) (τ : RefTy S R) (h : HasRefTy SS RS v τ) :
    SS.hasShape v τ.shape :=
  h.1

/-- Structural invariants over `shape` are invariant under attached refinements. -/
theorem refinement_independence {S R : Type} (Inv : S → Prop)
    (τ : RefTy S R) (extra : List R) :
    Inv (RefTy.mk τ.shape (τ.refs ++ extra)).shape ↔ Inv τ.shape :=
  Iff.rfl

/-- Subtyping factors into structural subtyping and refinement entailment. -/
theorem subtyping_orthogonal {V S R : Type} (SS : ShapeSystem V S) (RS : RefSystem V R)
    (τ₁ τ₂ : RefTy S R)
    (hShapeSub : ∀ v, SS.hasShape v τ₁.shape → SS.hasShape v τ₂.shape)
    (hRefEntail : ∀ v, SS.hasShape v τ₁.shape →
      (∀ r₁ ∈ τ₁.refs, RS.satisfies v r₁) →
      ∀ r₂ ∈ τ₂.refs, RS.satisfies v r₂) :
    ∀ v, HasRefTy SS RS v τ₁ → HasRefTy SS RS v τ₂ :=
  fun v ⟨hs, hr⟩ => ⟨hShapeSub v hs, hRefEntail v hs hr⟩

end Residual
