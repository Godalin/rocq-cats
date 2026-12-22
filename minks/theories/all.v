(** * Public Minks commands

    Import this module to declare and inspect mixins and structures. *)

From elpi Require Import elpi.
From Minks Require Import
  Mixin
  Struct
  Inspect
  Diagnostic.

Elpi Export minks.inspect As Minks.Inspect.
Elpi Export minks.diagnose As Minks.Resolve.
