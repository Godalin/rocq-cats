From Cats Require Import Cat.Core Cat.Cartesian.Core Cat.Product.Core Cat.Terminal.

Set Universe Polymorphism.

Section RelativeOnly.
Context {C : Cat} `{HC : !HasCart C}.

(* For an interactive trace, enable [Set Typeclasses Debug] before this
   definition and inspect the result with [Print relative_product]. *)
Definition relative_product := ProductF.

Check eq_refl : relative_product = @ProductF C (HasCart_hasProduct HC).
End RelativeOnly.

Section IndependentComponents.
Context {C : Cat} `{HT : !HasTerminal C} `{HP : !HasProduct C}.
Definition inferred_group : {D : Cat & HasCart D} := existT HasCart _ _.
Check eq_refl : inferred_group = existT HasCart C (MakeHasCart C HT HP).
End IndependentComponents.

Section SuppliedPack.
Context (P : CartCat).
Definition packed_product := ProductF.
Definition packed_group : HasCart P := _.
Check eq_refl : packed_product = @ProductF P (CartCat_hasProduct P).
Check eq_refl : packed_group = CartCatToHasCart P.
End SuppliedPack.

Section NonlocalPackExpression.
Context (mk : bool -> CartCat) (flag : bool).
Definition packed_expression : HasProduct (mk flag) := _.
Definition packed_export : HasCart (mk flag) := _.
Check eq_refl : packed_expression = CartCat_hasProduct (mk flag).
Check eq_refl : packed_export = CartCatToHasCart (mk flag).
End NonlocalPackExpression.

Section Missing.
Context (C : Cat).
Timeout 3 Fail Definition missing : HasProduct C := _.
Timeout 3 Fail Definition missing_group : HasCart C := _.
End Missing.

(* The choices are not instances. Only the canonical pack supplies them. *)
Module Type CanonicalSource.
Parameter C : Cat.
Parameter T : HasTerminal C.
Parameter P : HasProduct C.

Fail Definition before_registration : HasProduct C := _.
#[local] Canonical selected := MakeCartCat C T P.

Definition canonical_product : HasProduct C := _.
Definition canonical_interface : HasCart C := _.
Check eq_refl : canonical_product = CartCat_hasProduct selected.
Check eq_refl : canonical_interface = CartCatToHasCart selected.
End CanonicalSource.
