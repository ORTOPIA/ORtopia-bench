# Daily dispatch for a less-than-truckload carrier

## Operating objective

At the beginning of each operational day the carrier observes the cycle day and counts pallets by current terminal, final destination and promised day. City pickup and consignee service are exogenous. The objective is the expected sum of discounted net receipts from the specified day-zero inventory over all future days. A deterministic stationary instruction assigns one dispatch to each complete state. The timetable and demand pattern continue across every cycle boundary.

## Parameters and routing variable

The parameter data give the terminals, cycle length, one-day directed trailer services, capacities, fixed directed flat lengths, two next-terminal options per current terminal and destination, and the whole catalog of simultaneous movement quantities for each day. Waiting one day is available at every terminal. Each day's demand law lists entire manifests with exact probabilities. Draws on different days and in different cycles are independent. Day zero starts with the observed manifest from its support and zero previous carry. The routing variable counts whole pallets assigned to a next terminal or held, by final destination and due label.

C1 Balance accounts for all stock. C2 Capacity shares each scheduled trailer's space across all freight. C3 Integrality requires nonnegative whole-pallet allocations. C4 Load plan requires a single authorized vector for the day, with next terminals permitted for the freight's current location and destination. Freight left by that vector stays at its terminal. The empty plan holds everything. For these cases the printed diagonal inventory lookup, flows originating at their own destination and flows on absent arcs all read zero.

C5 Removal takes out carrier deliveries and automatic third-party handoffs. Each destination and due label has one possible release day across origins. Its due offset and the current age are counted forward from release. A final dispatch delivers by that evening and incurs lateness only for elapsed days beyond the due offset. For other pallets, begin at the receiving terminal the following morning, count scheduled movements and waits to the earliest possible delivery evening, and outsource if that evening is at least the threshold number of days late. C6 Arrivals adds the next joint manifest after removal. Any reachable feasible dispatch leaving a group in stock at its next possible release invalidates the case.

C7 Reward credits carrier deliveries, deducts the rate per pallet-day late and charges handoffs by pallet and shortest remaining directed flat distance from the receiving terminal. C8 Bellman value compares each feasible dispatch using today's reward and discounted expected successor value. C9 Policy choice selects one attaining dispatch at each state. Exact rational upper inequalities for every dispatch and equality for the selected instruction certify the value at the observed opening state.

The ten synthetic cases comprise three small cases with three terminals and three days, four medium cases with four terminals and three days, and three large cases with five terminals and four days. Their printed routing index counts are 81, 192 and 500. The file conventions supply the operands needed for these cases. The general transcription retains the diagonal and nonarc indexing issues, the implicit due label in the outsourcing test and its unspecified numerical catalogs, flat lengths and within-day laws.

## Scope of the published instances

The ten numerical inputs specify the physical loading options and a complete catalog of compliant plans for each day of the cycle. These are available actions. The policy chooses among them after observing the opening inventory. The three sizes contain three, four and five terminals with cycles of three, three and four days respectively. The objective remains infinite-horizon discounted net receipts conditional on the reported initial state.

Three to five terminals, cycles of two to four days, two available downstream terminals per origin/destination, complete catalog of physical dispatch plans, finite joint manifests with at most four daily outcomes and four pallets per outcome, a rational discount strictly between zero and one. All-action closure must fit the implementation limit of 128 states; freight must clear before its next release. Supply each state’s rational value and selected catalog plan.
