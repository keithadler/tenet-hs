/-! Kernel changes in Lean 4.37.0 that an external checker has to follow, from Lean's own tests:
lean4#15371 (tests/elab/3213.lean): a recursor's major premise whose type is a subsingleton structure (`And`) is
eta-expanded, and before it is reduced, so a proof with no normal form is never reduced;
lean4#15373 (tests/elab/12520_1.lean): structure eta against a partially applied constructor. -/

namespace Eta3213
section
variable (P Q : Prop) (A : Type) (f : P → Q → A) (x : P ∧ Q)

theorem ex1 : And.rec f ⟨x.1,x.2⟩ = f (And.left x) (And.right x) := rfl
theorem ex2 : (And.rec f ⟨x.1,x.2⟩ : A) = And.rec f x := rfl
end

set_option linter.defProp false

def tautext {A B : Prop} (a : A) (b : B)
: A = B := propext (Iff.intro (λ _ => b) (λ _ => a))
def True' : Prop := ∀ A : Prop, A → A
def delta : True' → True' := λ z : True' => z (True' → True') id z
def omega : True' := λ _ a => cast (tautext id a) delta
def Omega : True' := delta omega

def tt : True := Omega _ .intro

def f (h : True ∧ True) : Nat := And.rec (motive := fun _ => Nat) (fun _ _ => 1) h

theorem ex3 : f (Omega _ ⟨.intro,.intro⟩) = 1 := rfl
end Eta3213

namespace Eta12520
structure T where
  val : Bool
  proof : True

variable (x : True → T)

theorem ex4 : (T.mk (x True.intro).val) = (fun h => x h) := rfl
theorem ex5 : (fun h => x h) = x := rfl
theorem ex6 : (T.mk (x True.intro).val) = x := rfl
end Eta12520
