# Single-Vehicle Request Acceptance, Routing and Waiting

One vehicle serves customers in a specified region over a working day. It starts and ends at a depot. The duration of the working day, travel times between locations and the duration of each wait are known. All customers who requested service in advance must be served. A route exists that starts at the depot, serves all these customers and returns to the depot within the working day. Further requests arrive during the day according to a given joint distribution of arrival times and locations.

At each decision epoch the state records the current location and time, the assigned customers still awaiting service and the newly observed requests. At time zero the vehicle is at the depot, the pending customers are exactly the early customers and there are no newly observed requests. The operator chooses a deterministic policy that selects a feasible action from the current state at each epoch. The same state at the same epoch must yield the same action.

Each action determines which new requests to accept and the next destination. Each new request must be accepted or rejected irrevocably. Accepting a request commits the vehicle to serving that customer. The post-decision set of pending customers is the union of the previously pending customers and the newly accepted customers.

The destination may be a previously pending customer, a newly accepted customer, the current location or the depot. The depot cannot be selected while any assigned customer still requires a visit. Selecting the current location means waiting there. A route must exist from the current location through all assigned customers and back to the depot. Its travel time plus any waiting time chosen at this epoch must fit within the time remaining in the working day.

Before the terminal epoch, if the vehicle moves, the next decision occurs on arrival at the destination. The pending set at that next epoch is the post-decision set with the customer at the departure location removed. If the vehicle waits, the next decision occurs at the same location after the prescribed wait. In this case the pending sets immediately before and after the current decision must be identical.

At each subsequent nonterminal epoch, the newly observed requests are all those received after the preceding decision and up to and including the current decision time. The terminal epoch may be random. At that epoch the vehicle must be back at the depot no later than the end of the working day, with no pending customers and no newly observed requests.

The reward at each epoch is the number of newly accepted requests that arrived during the day. Given the initial state, maximize the expected sum of rewards from the initial through the terminal epoch.
