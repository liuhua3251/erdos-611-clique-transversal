/-
Copyright 2026 liuhua.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos611.Defs
public import Erdos611.Exchange
public import Erdos611.Threshold
public import Erdos611.Sharp

/-!
# Erdős Problem 611: the Bollobás–Erdős clique-transversal threshold

* `Erdos611.Defs`: maximal cliques, clique sizes and the clique transversal number `τ(G)`.
* `Erdos611.Exchange`: every graph without a universal vertex has a maximal clique of size at
  most `n + 2 - 2 √n` (the Bollobás–Cockayne bound in complement form).
* `Erdos611.Threshold`: the Bollobás–Erdős theorem `CliqueTransversal.bollobas_erdos`.
* `Erdos611.Sharp`: the matching construction `CliqueTransversal.bollobas_erdos_sharp`.
-/
